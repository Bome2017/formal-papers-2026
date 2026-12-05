module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaito Harada, Taisuke Izumi, "A Simple
   Algorithm for the Directed Multiple Source Replacement Paths Problem", arXiv:2608.16615,
   https://arxiv.org/abs/2608.16615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Dijkstra.ListInstance
public import Papers.arxiv_2608_16615.Landmarks
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Auxiliary Graph `H_s`, Distance Correctness (Lemma 6), and Edge-Count Bound (Lemma 7)

This module constructs the weighted directed auxiliary graph `H_s` for each source `s ∈ S` as a
`Cslib.Algorithms.Dijkstra.ListInstance` (`arXiv:2608.16615`, Section 3, "The Construction of
Auxiliary Graphs", lines 449–474), and proves:

- **Lemma 6 (`lem:correctness`, lines 477–503)**:
  1. Deterministically, `dist_{G \ e}(s, t) ≤ dist_{H_s}(z_s, q_{t, e})` for every landmark
     sample `L`, source `s`, and state `(t, e)` (the one-sided error guarantee).
  2. Under `FarDecompEvent G c S` (hence with probability at least `1 - n^{-(c+1)}`),
     `dist_{H_s}(z_s, q_{t, e}) = dist_{G \ e}(s, t)` holds for every `s ∈ S` and every state
     `(t, e)` simultaneously.
- **Lemma 7 (`lem:edge-count`, lines 524–546)**:
  Under `LandmarkSizeEvent c n σ` (hence with probability at least `1 - n^{-(c+1)}`), both the
  edge count `(auxGraph G c L s).m` and the exact candidate-edge scan count `auxBuildScanWork`
  are bounded by `(1 + (c + 6) + 2 (c + 6) (3 c + 7)) (m √(n / σ) + n²) (log₂ n)³` for every
  source `s ∈ S` simultaneously.

## Main definitions

- `Papers.arxiv_2608_16615.auxNumVerts`, `zVert`, `baseVert`, `stateVert`: vertex layout of `H_s`.
- `Papers.arxiv_2608_16615.auxGraph`: the auxiliary weighted digraph `H_s` as a
  `Cslib.Algorithms.Dijkstra.ListInstance`.
- `Papers.arxiv_2608_16615.auxBuildScanWork`: exact number of edge candidates scanned while
  constructing `H_s`.

## Main results

- `Papers.arxiv_2608_16615.auxGraph_dist_ge`: deterministic one-sided bound (`≥`).
- `Papers.arxiv_2608_16615.auxGraph_dist_eq_of_farEvent`: exactness under `FarDecompEvent`.
- `Papers.arxiv_2608_16615.auxGraph_correctness_whp` (Lemma 6, `lem:correctness`).
- `Papers.arxiv_2608_16615.auxBuildScanWork_le_of_sizeEvent` and
  `Papers.arxiv_2608_16615.auxGraph_edge_count_whp` (Lemma 7, `lem:edge-count`).
-/

public section

namespace Papers.arxiv_2608_16615

open Cslib.Algorithms.Dijkstra
open Cslib.Probability.PMF

/-! ### Vertex layout and adjacency-list builder for `H_s` -/

/-- Number of vertices of the auxiliary graph `H_s`: super source `z_s`, `n` base vertices `b_v`,
and one state vertex `q_{t, e}` per state `(t, e)`. -/
@[expose] def auxNumVerts {n : ℕ} (G : AdjDigraph n) (s : Fin n) : ℕ :=
  1 + n + (allStates G s).length

/-- The number of vertices of `H_s` is at most `n² + 1`. -/
theorem auxNumVerts_le {n : ℕ} (G : AdjDigraph n) (s : Fin n) :
    auxNumVerts G s ≤ n * n + 1 := by
  have hst := length_allStates_le G s
  have h1 : n + n * (n - 1) = n * n := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  unfold auxNumVerts
  omega

/-- Super source vertex `z_s` of `H_s`. -/
@[expose] def zVert {n : ℕ} (G : AdjDigraph n) (s : Fin n) : Fin (auxNumVerts G s) :=
  ⟨0, by unfold auxNumVerts; omega⟩

/-- Base vertex `b_v` of `H_s` for `v ∈ V`. -/
@[expose] def baseVert {n : ℕ} (G : AdjDigraph n) (s : Fin n) (v : Fin n) :
    Fin (auxNumVerts G s) :=
  ⟨1 + v.1, by unfold auxNumVerts; omega⟩

/-- State vertex `q_{t, e}` of `H_s` for the `i`-th enumerated state in `allStates G s`. -/
@[expose] def stateVert {n : ℕ} (G : AdjDigraph n) (s : Fin n)
    (i : Fin (allStates G s).length) : Fin (auxNumVerts G s) :=
  ⟨1 + n + i.1, by unfold auxNumVerts; omega⟩

theorem zVert_ne_baseVert {n : ℕ} (G : AdjDigraph n) (s v : Fin n) :
    zVert G s ≠ baseVert G s v := by
  intro h
  have := congrArg Fin.val h
  simp only [zVert, baseVert] at this
  omega

theorem zVert_ne_stateVert {n : ℕ} (G : AdjDigraph n) (s : Fin n)
    (i : Fin (allStates G s).length) :
    zVert G s ≠ stateVert G s i := by
  intro h
  have := congrArg Fin.val h
  simp only [zVert, stateVert] at this
  omega

theorem baseVert_ne_stateVert {n : ℕ} (G : AdjDigraph n) (s v : Fin n)
    (i : Fin (allStates G s).length) :
    baseVert G s v ≠ stateVert G s i := by
  intro h
  have := congrArg Fin.val h
  simp only [baseVert, stateVert] at this
  omega

theorem baseVert_inj {n : ℕ} (G : AdjDigraph n) (s : Fin n) {u v : Fin n}
    (h : baseVert G s u = baseVert G s v) : u = v := by
  have := congrArg Fin.val h
  simp only [baseVert] at this
  exact Fin.ext (by omega)

theorem stateVert_inj {n : ℕ} (G : AdjDigraph n) (s : Fin n)
    {i j : Fin (allStates G s).length}
    (h : stateVert G s i = stateVert G s j) : i = j := by
  have := congrArg Fin.val h
  simp only [stateVert] at this
  exact Fin.ext (by omega)

/-- Bucket a list of directed weighted edges `(u, v, w)` into outgoing adjacency lists. -/
def adjOfEdges (N : ℕ) (es : List (Fin N × Fin N × ℕ)) (u : Fin N) : List (Fin N × ℕ) :=
  es.filterMap fun e => if e.1 = u then some (e.2.1, e.2.2) else none

/-- Membership in `adjOfEdges N es u` corresponds exactly to membership in `es`. -/
theorem mem_adjOfEdges_iff {N : ℕ} (es : List (Fin N × Fin N × ℕ)) (u v : Fin N) (w : ℕ) :
    (v, w) ∈ adjOfEdges N es u ↔ (u, v, w) ∈ es := by
  unfold adjOfEdges
  simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, b, c⟩, hmem, rfl, rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(u, v, w), hmem, rfl, rfl, rfl⟩

/-- The total length of all adjacency lists in `adjOfEdges N es` equals `es.length`. -/
theorem sum_length_adjOfEdges (N : ℕ) (es : List (Fin N × Fin N × ℕ)) :
    ∑ u : Fin N, (adjOfEdges N es u).length = es.length := by
  induction es with
  | nil => simp [adjOfEdges]
  | cons e es ih =>
    have hcons (u : Fin N) :
        (adjOfEdges N (e :: es) u).length =
          (if e.1 = u then 1 else 0) + (adjOfEdges N es u).length := by
      by_cases h : e.1 = u
      · simp [adjOfEdges, h]; omega
      · simp [adjOfEdges, h]
    simp_rw [hcons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : (∑ u : Fin N, if e.1 = u then 1 else 0) = 1 := by
      simp
    omega

/-! ### Construction of `H_s` (Section 3, lines 449–474) -/

/-- Integer floor threshold `⌊Δ_k⌋` for `dist(r, t) ≤ Δ_k`. -/
noncomputable def deltaFloor (c : ℝ) (n σ k : ℕ) : ℕ :=
  Nat.floor (delta c n σ k)

/-- Integer ceiling threshold `⌈Δ_k⌉` for `dist(v, t) < Δ_k` and `Δ_k ≤ dist(v, t)`. -/
noncomputable def deltaCeil (c : ℝ) (n σ k : ℕ) : ℕ :=
  Nat.ceil (delta c n σ k)

/-- Predecessor vertex in `H_s` for vertex `v` and failed tree edge head `y`: returns `q_{v, e}`
if `(v, y)` is in the state table (i.e. `e ∈ π(s, v)`), and `b_v` otherwise (`e ∉ π(s, v)`). -/
def predVert {n : ℕ} (G : AdjDigraph n) (s : Fin n)
    (tbl : Fin n → Fin n → Option (Fin (allStates G s).length)) (v y : Fin n) :
    Fin (auxNumVerts G s) :=
  match tbl v y with
  | none => baseVert G s v
  | some j => stateVert G s j

/-- Type 1 edges of `H_s` (base edges): `(z_s, b_v)` of weight `dist(s, v)` for each reachable
`v ∈ V`. -/
def baseEdges {n : ℕ} (G : AdjDigraph n) (s : Fin n) :
    List (Fin (auxNumVerts G s) × Fin (auxNumVerts G s) × ℕ) :=
  (List.finRange n).filterMap fun v =>
    match (bfs G s).dist v with
    | none => none
    | some d => some (zVert G s, baseVert G s v, d)

/-- Type 2 edges of `H_s` (near state edges): for each near state `q_{t, e}` and each incoming
arc `(v, t) ≠ e`, add weight-`1` edge from `b_v` (if `e ∉ π(s, v)`) or `q_{v, e}` (if
`e ∈ π(s, v)`) to `q_{t, e}`. -/
def nearStateEdgesWith {n : ℕ} (G : AdjDigraph n) (s : Fin n)
    (tbl : Fin n → Fin n → Option (Fin (allStates G s).length)) (d0Ceil : ℕ) :
    List (Fin (auxNumVerts G s) × Fin (auxNumVerts G s) × ℕ) :=
  (List.finRange (allStates G s).length).flatMap fun i =>
    let p := (allStates G s)[i]
    let t := p.1
    let y := p.2
    if stateDistToTarget G s t y < d0Ceil then
      (G.inAdj t).filterMap fun v =>
        if (bfs G s).parent y = some v ∧ y = t then
          none
        else
          some (predVert G s tbl v y, stateVert G s i, 1)
    else
      []

/-- Type 3 edges of `H_s` (far state edges): for each `k`-far state `q_{t, e}` and each landmark
`r ∈ L_k \ {t}` with `dist(r, t) ≤ Δ_k`, add edge of weight `dist(r, t)` from `b_r` (if
`e ∉ π(s, r)`) or `q_{r, e}` (if `e ∈ π(s, r)`) to `q_{t, e}`. -/
def farStateEdgesWith {n σ : ℕ} (G : AdjDigraph n) (s : Fin n)
    (tbl : Fin n → Fin n → Option (Fin (allStates G s).length))
    (dCeil : ℕ → ℕ) (dFloor : ℕ → ℕ)
    (landmarkDist : Fin n → Fin n → Option ℕ)
    (L : LandmarkSample n σ) :
    List (Fin (auxNumVerts G s) × Fin (auxNumVerts G s) × ℕ) :=
  (List.finRange (allStates G s).length).flatMap fun i =>
    let p := (allStates G s)[i]
    let t := p.1
    let y := p.2
    (List.finRange (maxLevel n σ + 1)).flatMap fun k =>
      if dCeil k.1 ≤ stateDistToTarget G s t y ∧
          stateDistToTarget G s t y < dCeil (k.1 + 1) then
        (landmarkList L k).filterMap fun r =>
          if r = t then
            none
          else
            match landmarkDist r t with
            | none => none
            | some d =>
              if d ≤ dFloor k.1 then
                some (predVert G s tbl r y, stateVert G s i, d)
              else
                none
      else
        []

/-- Complete edge list of the auxiliary graph `H_s` using exact scales `Δ_k` and precomputed BFS
distances `(bfs G r).dist`. -/
noncomputable def auxEdgeList {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) :
    List (Fin (auxNumVerts G s) × Fin (auxNumVerts G s) × ℕ) :=
  baseEdges G s ++
    nearStateEdgesWith G s (stateTable G s) (deltaCeil c n σ 0) ++
    farStateEdgesWith G s (stateTable G s) (deltaCeil c n σ) (deltaFloor c n σ)
      (fun r t => (bfs G r).dist t) L

/-- **The weighted directed auxiliary graph `H_s`** (`arXiv:2608.16615`, Section 3, L449–474),
instantiated directly as a `Cslib.Algorithms.Dijkstra.ListInstance` so that
`Cslib.Algorithms.Lean.Dijkstra.dijkstra` runs on it directly. -/
@[expose] noncomputable def auxGraph {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) : ListInstance where
  n := auxNumVerts G s
  adj := adjOfEdges (auxNumVerts G s) (auxEdgeList G c L s)
  source := zVert G s

/-- The edge count `(auxGraph G c L s).m` equals `(auxEdgeList G c L s).length`. -/
theorem auxGraph_m_eq_length {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) :
    (auxGraph G c L s).m = (auxEdgeList G c L s).length := by
  change ∑ u : Fin (auxNumVerts G s),
    (adjOfEdges (auxNumVerts G s) (auxEdgeList G c L s) u).length = (auxEdgeList G c L s).length
  exact sum_length_adjOfEdges (auxNumVerts G s) (auxEdgeList G c L s)

/-- Exact count of candidate edges scanned while generating base, near-state, and far-state
edges of `H_s` (`arXiv:2608.16615`, Lemma 8 proof, L560–562). -/
noncomputable def auxBuildScanWork {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) : ℕ :=
  n +
  ((List.finRange (allStates G s).length).map fun i =>
    let p := (allStates G s)[i]
    if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
      (G.inAdj p.1).length
    else 0).sum +
  ((List.finRange (allStates G s).length).map fun i =>
    let p := (allStates G s)[i]
    ((List.finRange (maxLevel n σ + 1)).map fun k =>
      if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
          stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
        (landmarkList L k).length
      else 0).sum).sum

/-- Every edge of `H_s` comes from a scanned candidate, so `H_s.m ≤ auxBuildScanWork`. -/
theorem auxGraph_m_le_scanWork {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) :
    (auxGraph G c L s).m ≤ auxBuildScanWork G c L s := by
  rw [auxGraph_m_eq_length, auxEdgeList, List.length_append, List.length_append]
  have h1 : (baseEdges G s).length ≤ n := by
    unfold baseEdges
    exact (List.length_filterMap_le _ _).trans (by simp)
  have h2 : (nearStateEdgesWith G s (stateTable G s) (deltaCeil c n σ 0)).length ≤
      ((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
          (G.inAdj p.1).length
        else 0).sum := by
    unfold nearStateEdgesWith
    rw [List.length_flatMap]
    refine List.sum_le_sum fun i _ => ?_
    dsimp only
    split_ifs
    · exact List.length_filterMap_le _ _
    · simp
  have h3 :
      (farStateEdgesWith G s (stateTable G s) (deltaCeil c n σ) (deltaFloor c n σ)
        (fun r t => (bfs G r).dist t) L).length ≤
      ((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        ((List.finRange (maxLevel n σ + 1)).map fun k =>
          if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
              stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
            (landmarkList L k).length
          else 0).sum).sum := by
    unfold farStateEdgesWith
    rw [List.length_flatMap]
    refine List.sum_le_sum fun i _ => ?_
    rw [List.length_flatMap]
    refine List.sum_le_sum fun k _ => ?_
    dsimp only
    split_ifs
    · exact List.length_filterMap_le _ _
    · simp
  unfold auxBuildScanWork
  omega

/-! ### Edge realization and Lemma 6 (`lem:correctness`) -/

/-- Helper: every edge in `auxGraph` has a realization in `G` or `G \ e`. -/
private theorem auxEdge_realized {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (L : LandmarkSample n σ) (s : Fin n)
    {a b : Fin (auxNumVerts G s)} {w : ℕ}
    (he : (a, b, w) ∈ auxEdgeList G c L s) :
    (∃ v : Fin n, a = zVert G s ∧ b = baseVert G s v ∧ dist G.toDigraph s v = (w : ℕ∞)) ∨
    (∃ (i : Fin (allStates G s).length) (u v : Fin n),
      let p := (allStates G s)[i]
      b = stateVert G s i ∧
      (bfs G s).parent p.2 = some u ∧
      dist (deleteEdge G.toDigraph (u, p.2)) v p.1 ≤ (w : ℕ∞) ∧
      ((a = baseVert G s v ∧ ¬ IsState G s v (u, p.2)) ∨
       (∃ j : Fin (allStates G s).length,
          a = stateVert G s j ∧ (allStates G s)[j] = (v, p.2)))) := by
  unfold auxEdgeList at he
  rw [List.mem_append, List.mem_append] at he
  rcases he with (hbase | hnear) | hfar
  · left
    unfold baseEdges at hbase
    rw [List.mem_filterMap] at hbase
    obtain ⟨v, _, hv⟩ := hbase
    cases hd : (bfs G s).dist v with
    | none => simp [hd] at hv
    | some d =>
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl⟩ := hv
      exact ⟨v, rfl, rfl, (bfs_dist_eq_some_iff G s v d).mp hd⟩
  · right
    unfold nearStateEdgesWith at hnear
    rw [List.mem_flatMap] at hnear
    obtain ⟨i, _, hi⟩ := hnear
    set p := (allStates G s)[i]
    have hp_mem : p.2 ∈ treeHeads G s p.1 :=
      (mem_allStates_iff G s p.1 p.2).mp (List.getElem_mem i.isLt)
    obtain ⟨_, _, u, _, _, _, _, hpu, _, _⟩ := mem_treeHeads_spec G s p.1 p.2 hp_mem
    dsimp only at hi
    by_cases hlt : stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0
    · rw [ite_eq_left hlt, List.mem_filterMap] at hi
      obtain ⟨v, hv_in, hv_eq⟩ := hi
      by_cases hbad : (bfs G s).parent p.2 = some v ∧ p.2 = p.1
      · rw [ite_eq_left hbad] at hv_eq; cases hv_eq
      · rw [ite_eq_right hbad] at hv_eq
        simp only [Option.some.injEq, Prod.mk.injEq] at hv_eq
        obtain ⟨ha, hb, hw⟩ := hv_eq
        have hv_ne : (v, p.1) ≠ (u, p.2) := by
          intro hEq
          obtain ⟨rfl, hpt⟩ := Prod.mk.inj hEq
          exact hbad ⟨hpu, hpt.symm⟩
        have hadj : (deleteEdge G.toDigraph (u, p.2)).Adj v p.1 :=
          ⟨(G.mem_inAdj_iff_adj v p.1).mp hv_in, hv_ne⟩
        have hdist_le : dist (deleteEdge G.toDigraph (u, p.2)) v p.1 ≤ (w : ℕ∞) := by
          rw [← hw]
          exact dist_le_one_of_adj hadj
        refine ⟨i, u, v, hb.symm, hpu, hdist_le, ?_⟩
        unfold predVert at ha
        cases htbl : stateTable G s v p.2 with
        | none =>
          simp only [htbl] at ha
          left
          refine ⟨ha.symm, fun hst => ?_⟩
          exact (stateTable_eq_none_iff G s v p.2).mp htbl hst.head_mem
        | some j =>
          simp only [htbl] at ha
          right
          exact ⟨j, ha.symm, (stateTable_eq_some_iff G s v p.2 j).mp htbl⟩
    · simp [hlt] at hi
  · right
    unfold farStateEdgesWith at hfar
    rw [List.mem_flatMap] at hfar
    obtain ⟨i, _, hi⟩ := hfar
    dsimp only at hi
    rw [List.mem_flatMap] at hi
    obtain ⟨k, _, hk⟩ := hi
    set p := (allStates G s)[i]
    have hp_mem : p.2 ∈ treeHeads G s p.1 :=
      (mem_allStates_iff G s p.1 p.2).mp (List.getElem_mem i.isLt)
    obtain ⟨_, _, u, _, _, _, _, hpu, _, _⟩ := mem_treeHeads_spec G s p.1 p.2 hp_mem
    by_cases hkf : deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
        stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1)
    · rw [ite_eq_left hkf, List.mem_filterMap] at hk
      obtain ⟨r, _, hr_eq⟩ := hk
      by_cases hrt_eq : r = p.1
      · simp [hrt_eq] at hr_eq
      · simp only [hrt_eq, ↓reduceIte] at hr_eq
        cases hdrt : (bfs G r).dist p.1 with
        | none => simp [hdrt] at hr_eq
        | some drt =>
          simp only [hdrt] at hr_eq
          by_cases hdrt_le : drt ≤ deltaFloor c n σ k.1
          · simp only [hdrt_le, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr_eq
            obtain ⟨ha, hb, hw⟩ := hr_eq
            have hΔ_nonneg : 0 ≤ delta c n σ k.1 := (delta_pos hc hn hσ k.1).le
            have h1 : (drt : ℝ) ≤ delta c n σ k.1 :=
              (Nat.le_floor_iff hΔ_nonneg).mp hdrt_le
            have h2 : delta c n σ k.1 ≤ (stateDistToTarget G s p.1 p.2 : ℝ) :=
              Nat.ceil_le.mp hkf.1
            have hle_nat : drt ≤ stateDistToTarget G s p.1 p.2 := by
              exact_mod_cast (h1.trans h2)
            have hdvt : dist G.toDigraph p.2 p.1 = (stateDistToTarget G s p.1 p.2 : ℕ∞) :=
              (stateDistToTarget_eq_dist G s p.1 p.2 hp_mem).symm
            have hdrt_G : dist G.toDigraph r p.1 = (drt : ℕ∞) :=
              (bfs_dist_eq_some_iff G r p.1 drt).mp hdrt
            have havoid : dist (deleteEdge G.toDigraph (u, p.2)) r p.1 = (drt : ℕ∞) :=
              dist_deleteEdge_eq_of_le_dist_head hdrt_G hdvt hle_nat
            refine ⟨i, u, r, hb.symm, hpu, by rw [← hw, havoid], ?_⟩
            unfold predVert at ha
            cases htbl : stateTable G s r p.2 with
            | none =>
              simp only [htbl] at ha
              left
              refine ⟨ha.symm, fun hst => ?_⟩
              exact (stateTable_eq_none_iff G s r p.2).mp htbl hst.head_mem
            | some j =>
              simp only [htbl] at ha
              right
              exact ⟨j, ha.symm, (stateTable_eq_some_iff G s r p.2 j).mp htbl⟩
          · simp [hdrt_le] at hr_eq
    · simp [hkf] at hk

/-- Helper: any path in `H_s` from `z_s` to vertex `x` has weight at least the corresponding
graph distance (`0` at `z_s`, `dist(s, v)` at `b_v`, `dist_{G \ e}(s, t)` at `q_{t, e}`). -/
private theorem auxGraph_path_ge {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (L : LandmarkSample n σ) (s : Fin n)
    {x : (auxGraph G c L s).toInstance.Vertex}
    (p : Quiver.Path (V := (auxGraph G c L s).toInstance.Vertex)
      (zVert G s : (auxGraph G c L s).toInstance.Vertex) x) :
    (∀ v : Fin n, x = baseVert G s v →
      dist G.toDigraph s v ≤ p.addWeight (auxGraph G c L s).toInstance.arrowWeight) ∧
    (∀ (i : Fin (allStates G s).length) (u : Fin n),
      x = stateVert G s i → (bfs G s).parent (allStates G s)[i].2 = some u →
      dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1 ≤
        p.addWeight (auxGraph G c L s).toInstance.arrowWeight) := by
  induction p with
  | nil =>
    refine ⟨fun v hv => absurd hv (zVert_ne_baseVert G s v),
      fun i _ hi _ => absurd hi (zVert_ne_stateVert G s i)⟩
  | @cons a b p edge ih =>
    have hedge_mem : (a, b, edge.1) ∈ auxEdgeList G c L s := by
      have hlight : (auxGraph G c L s).lightest a b = some edge.1 := edge.2
      have hadj := ((auxGraph G c L s).lightest_eq_some_iff.mp hlight).1
      exact (mem_adjOfEdges_iff _ a b edge.1).mp hadj
    have hweight : (p.cons edge).addWeight (auxGraph G c L s).toInstance.arrowWeight =
        p.addWeight (auxGraph G c L s).toInstance.arrowWeight + (edge.1 : ℕ∞) :=
      Quiver.Path.addWeight_cons (auxGraph G c L s).toInstance.arrowWeight p edge
    rw [hweight]
    rcases auxEdge_realized G hc hn hσ L s hedge_mem with
      ⟨v₀, _, hb_eq, hdist_v₀⟩ | ⟨i₀, u₀, v₀, hb_eq, hpu₀, hdist_vt, hpred⟩
    · refine ⟨fun v hv => ?_, fun i _ hi _ =>
        absurd (hb_eq.symm.trans hi) (baseVert_ne_stateVert G s v₀ i)⟩
      have hv_eq : v = v₀ := baseVert_inj G s (hv.symm.trans hb_eq)
      subst hv_eq
      rw [hdist_v₀]
      exact le_add_left le_rfl
    · refine ⟨fun v hv => absurd (hv.symm.trans hb_eq) (baseVert_ne_stateVert G s v i₀),
        fun i u hi hpu => ?_⟩
      have hi_eq : i = i₀ := stateVert_inj G s (hi.symm.trans hb_eq)
      subst hi_eq
      have hu_eq : u = u₀ := Option.some.inj (hpu.symm.trans hpu₀)
      subst hu_eq
      rcases hpred with ⟨ha_eq, hnotSt⟩ | ⟨j, ha_eq, hj_eq⟩
      · have hdist_sv : dist G.toDigraph s v₀ ≤
            p.addWeight (auxGraph G c L s).toInstance.arrowWeight := ih.1 v₀ ha_eq
        have hsurv : dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s v₀ =
            dist G.toDigraph s v₀ :=
          dist_deleteEdge_eq_of_not_isState G s v₀ (u, (allStates G s)[i].2) hnotSt
        calc
          dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1
              ≤ dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s v₀ +
                  dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) v₀ (allStates G s)[i].1 :=
                dist_triangle _ _ _ _
          _ ≤ p.addWeight (auxGraph G c L s).toInstance.arrowWeight + (edge.1 : ℕ∞) :=
                add_le_add (hsurv.le.trans hdist_sv) hdist_vt
      · have hpu_j : (bfs G s).parent (allStates G s)[j].2 = some u := by
          rw [hj_eq]; exact hpu
        have hdist_sv := ih.2 j u ha_eq hpu_j
        rw [hj_eq] at hdist_sv
        calc
          dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1
              ≤ dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s v₀ +
                  dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) v₀ (allStates G s)[i].1 :=
                dist_triangle _ _ _ _
          _ ≤ p.addWeight (auxGraph G c L s).toInstance.arrowWeight + (edge.1 : ℕ∞) :=
                add_le_add hdist_sv hdist_vt

/-- **Lemma 6 deterministic direction (`≥`, `arXiv:2608.16615`, L483–492):** For every landmark
sample `L`, source `s`, and state `i` representing `(t, e)`,
`dist_{G \ e}(s, t) ≤ dist_{H_s}(z_s, q_{t, e})`. -/
theorem auxGraph_dist_ge {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (L : LandmarkSample n σ) (s : Fin n)
    (i : Fin (allStates G s).length) {u : Fin n}
    (hpu : (bfs G s).parent (allStates G s)[i].2 = some u) :
    dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1 ≤
      (auxGraph G c L s).dist (zVert G s) (stateVert G s i) := by
  unfold ListInstance.dist Instance.dist
  refine le_iInf fun p => ?_
  exact (auxGraph_path_ge G hc hn hσ L s p).2 i u rfl hpu

/-- Helper: any edge `(a, b, w) ∈ auxEdgeList` yields the triangle bound
`H_s.dist z_s b ≤ H_s.dist z_s a + w`. -/
private theorem auxGraph_dist_le_of_mem_edgeList {n σ : ℕ} (G : AdjDigraph n) (c : ℝ)
    (L : LandmarkSample n σ) (s : Fin n) {a b : Fin (auxNumVerts G s)} {w : ℕ}
    (he : (a, b, w) ∈ auxEdgeList G c L s) :
    (auxGraph G c L s).dist (zVert G s) b ≤
      (auxGraph G c L s).dist (zVert G s) a + (w : ℕ∞) := by
  have hadj : (b, w) ∈ (auxGraph G c L s).adj a := (mem_adjOfEdges_iff _ a b w).mpr he
  cases hlight : (auxGraph G c L s).lightest a b with
  | none =>
    exact absurd hadj (((auxGraph G c L s).lightest_eq_none_iff.mp hlight) w)
  | some w' =>
    have hw'_le : w' ≤ w := ((auxGraph G c L s).lightest_eq_some_iff.mp hlight).2 w hadj
    have hstep : (auxGraph G c L s).toInstance.dist (auxGraph G c L s).toInstance.source b ≤
        (auxGraph G c L s).toInstance.dist (auxGraph G c L s).toInstance.source a + (w' : ℕ∞) :=
      (auxGraph G c L s).toInstance.dist_le_edge hlight
    exact hstep.trans (add_le_add le_rfl (Nat.cast_le.mpr hw'_le))

/-- **Lemma 6 (`≤` under `FarDecompEvent`, `arXiv:2608.16615`, L494–503):** Under the good event
of Lemma 5, `dist_{H_s}(z_s, q_{t, e}) = dist_{G \ e}(s, t)` holds for every source `s ∈ S` and
every state `(t, e)` simultaneously. -/
theorem auxGraph_dist_eq_of_farEvent {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : 1 ≤ S.card)
    {L : LandmarkSample n S.card} (hL : L ∈ FarDecompEvent G c S)
    {s : Fin n} (hs : s ∈ S) (i : Fin (allStates G s).length) {u : Fin n}
    (hpu : (bfs G s).parent (allStates G s)[i].2 = some u) :
    (auxGraph G c L s).dist (zVert G s) (stateVert G s i) =
      dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1 := by
  refine le_antisymm ?_ (auxGraph_dist_ge G hc hn hS L s i hpu)
  -- Strong induction on `d = dist_{G \ e}(s, t)`.
  suffices hstrong : ∀ d : ℕ, ∀ (i : Fin (allStates G s).length) (u : Fin n),
      (bfs G s).parent (allStates G s)[i].2 = some u →
      dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1 = (d : ℕ∞) →
      (auxGraph G c L s).dist (zVert G s) (stateVert G s i) ≤ (d : ℕ∞) by
    cases hd : dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s (allStates G s)[i].1
        using ENat.recTopCoe with
    | top => exact le_top
    | coe d => exact hstrong d i u hpu hd
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i u hpu hd
    set t := (allStates G s)[i].1
    set y := (allStates G s)[i].2
    have hy_mem : y ∈ treeHeads G s t :=
      (mem_allStates_iff G s t y).mp (List.getElem_mem i.isLt)
    have hst : IsState G s t (u, y) := IsState.mk' hy_mem hpu
    -- Both the near and `k`-far cases yield a predecessor `(v, w)` with `1 ≤ w ≤ d`,
    -- `dist_{G \ e}(s, v) = d - w`, and `(predVert v y, stateVert i, w) ∈ auxEdgeList`.
    have hstep : ∃ (v : Fin n) (w : ℕ),
        1 ≤ w ∧ w ≤ d ∧
        dist (deleteEdge G.toDigraph (u, y)) s v = ((d - w : ℕ) : ℕ∞) ∧
        (predVert G s (stateTable G s) v y, stateVert G s i, w) ∈ auxEdgeList G c L s := by
      rcases state_partition G hc hn hS hst with hnear | ⟨k, hfar, _⟩
      · -- Near state case (`w = 1`).
        have hd_pos : 0 < d := by
          obtain ⟨dt, dy, _, ht, _, hdy1, hdydt, _, _, _⟩ := mem_treeHeads_spec G s t y hy_mem
          have hdst : dist G.toDigraph s t = (dt : ℕ∞) := (bfs_dist_eq_some_iff G s t dt).mp ht
          have hle := dist_le_deleteEdge G.toDigraph (u, y) s t
          rw [hdst, hd] at hle
          have : dt ≤ d := Nat.cast_le.mp hle
          omega
        obtain ⟨P, _, hP_len⟩ := exists_shortest_isPath hd
        obtain ⟨v, P₁, hvt, hP₁_len, _⟩ := P.split_last (by omega)
        have hlen' : P₁.length + (Walk.cons hvt .nil).length = d := by
          simp only [Walk.length_cons, Walk.length_nil]; omega
        obtain ⟨hdist_sv, _⟩ := dist_split_of_shortest hd hlen'
        have hsv_eq : dist (deleteEdge G.toDigraph (u, y)) s v = ((d - 1 : ℕ) : ℕ∞) := by
          rw [hdist_sv, show P₁.length = d - 1 by omega]
        have hv_in : v ∈ G.inAdj t := (G.mem_inAdj_iff_adj v t).mpr hvt.1
        have hnot_eq : ¬ ((bfs G s).parent y = some v ∧ y = t) := by
          rintro ⟨hpv, hyt⟩
          have hvu : v = u := Option.some.inj (hpv.symm.trans hpu)
          exact hvt.2 (Prod.ext hvu hyt.symm)
        have hnear_lt : stateDistToTarget G s t y < deltaCeil c n S.card 0 :=
          Nat.lt_ceil.mpr hnear.lt_delta
        have hedge : (predVert G s (stateTable G s) v y, stateVert G s i, 1) ∈
            auxEdgeList G c L s := by
          unfold auxEdgeList
          rw [List.mem_append, List.mem_append]
          left; right
          unfold nearStateEdgesWith
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          change (predVert G s (stateTable G s) v y, stateVert G s i, 1) ∈
            if stateDistToTarget G s t y < deltaCeil c n S.card 0 then
              (G.inAdj t).filterMap fun v' =>
                if (bfs G s).parent y = some v' ∧ y = t then none
                else some (predVert G s (stateTable G s) v' y, stateVert G s i, 1)
            else []
          rw [ite_eq_left hnear_lt, List.mem_filterMap]
          exact ⟨v, hv_in, by rw [ite_eq_right hnot_eq]⟩
        exact ⟨v, 1, le_rfl, hd_pos, hsv_eq, hedge⟩
      · -- `k`-far state case (`w = dist(r, t) ≥ 1`).
        have hdecomp : dist (deleteEdge G.toDigraph (u, y)) s t =
            farLandmarkMin G c L k s t (u, y) :=
          FarDecompEvent.eq_farLandmarkMin hL hs t (u, y) k hfar
        obtain ⟨r, drt, hr_mem, hr_ne, hdrt, hdrt_le, hsum⟩ :=
          exists_attaining_farLandmarkMin G c L k s t (u, y) (hdecomp.symm.trans hd)
        have hdrt_pos : 1 ≤ drt := by
          have h1 := one_le_dist_of_ne (G := G.toDigraph) hr_ne
          rw [hdrt] at h1
          exact Nat.cast_le.mp h1
        have hsr_eq : dist (deleteEdge G.toDigraph (u, y)) s r = ((d - drt : ℕ) : ℕ∞) ∧
            drt ≤ d := by
          cases hsr : dist (deleteEdge G.toDigraph (u, y)) s r using ENat.recTopCoe with
          | top =>
            rw [hsr] at hsum
            simp at hsum
          | coe dsr =>
            rw [hsr, ← Nat.cast_add, Nat.cast_inj] at hsum
            exact ⟨by rw [show d - drt = dsr by omega], by omega⟩
        have hfar_ceil :
            deltaCeil c n S.card k.1 ≤ stateDistToTarget G s t y ∧
            stateDistToTarget G s t y < deltaCeil c n S.card (k.1 + 1) :=
          ⟨Nat.ceil_le.mpr hfar.ge_delta, Nat.lt_ceil.mpr hfar.lt_delta_succ⟩
        have hdrt_fl : drt ≤ deltaFloor c n S.card k.1 :=
          (Nat.le_floor_iff (delta_pos hc hn hS k.1).le).mpr hdrt_le
        have hbfs_rt : (bfs G r).dist t = some drt :=
          (bfs_dist_eq_some_iff G r t drt).mpr hdrt
        have hedge : (predVert G s (stateTable G s) r y, stateVert G s i, drt) ∈
            auxEdgeList G c L s := by
          unfold auxEdgeList
          rw [List.mem_append]
          right
          unfold farStateEdgesWith
          rw [List.mem_flatMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          change (predVert G s (stateTable G s) r y, stateVert G s i, drt) ∈
            (List.finRange (maxLevel n S.card + 1)).flatMap fun k' =>
              if deltaCeil c n S.card k'.1 ≤ stateDistToTarget G s t y ∧
                  stateDistToTarget G s t y < deltaCeil c n S.card (k'.1 + 1) then
                (landmarkList L k').filterMap fun r' =>
                  if r' = t then none
                  else match (bfs G r').dist t with
                    | none => none
                    | some d' => if d' ≤ deltaFloor c n S.card k'.1 then
                        some (predVert G s (stateTable G s) r' y, stateVert G s i, d') else none
              else []
          rw [List.mem_flatMap]
          refine ⟨k, List.mem_finRange k, ?_⟩
          rw [ite_eq_left hfar_ceil, List.mem_filterMap]
          refine ⟨r, (mem_landmarkList_iff L k r).mpr hr_mem, ?_⟩
          rw [ite_eq_right hr_ne, hbfs_rt]
          dsimp only
          rw [ite_eq_left hdrt_fl]
        exact ⟨r, drt, hdrt_pos, hsr_eq.2, hsr_eq.1, hedge⟩
    obtain ⟨v, w, hw1, hwd, hdist_sv, hedge⟩ := hstep
    have htri := auxGraph_dist_le_of_mem_edgeList G c L s hedge
    have hpred_le :
        (auxGraph G c L s).dist (zVert G s) (predVert G s (stateTable G s) v y) ≤
          ((d - w : ℕ) : ℕ∞) := by
      unfold predVert
      cases htbl : stateTable G s v y with
      | none =>
        have hnot_st : ¬ IsState G s v (u, y) := fun hst =>
          (stateTable_eq_none_iff G s v y).mp htbl hst.head_mem
        have hdist_G_sv : dist G.toDigraph s v = ((d - w : ℕ) : ℕ∞) := by
          rw [← dist_deleteEdge_eq_of_not_isState G s v (u, y) hnot_st, hdist_sv]
        have hbfs_sv : (bfs G s).dist v = some (d - w) :=
          (bfs_dist_eq_some_iff G s v (d - w)).mpr hdist_G_sv
        have hbase : (zVert G s, baseVert G s v, d - w) ∈ auxEdgeList G c L s := by
          unfold auxEdgeList
          rw [List.mem_append, List.mem_append]
          left; left
          unfold baseEdges
          rw [List.mem_filterMap]
          exact ⟨v, List.mem_finRange v, by simp [hbfs_sv]⟩
        have h1 := auxGraph_dist_le_of_mem_edgeList G c L s hbase
        have h0 : (auxGraph G c L s).dist (zVert G s) (zVert G s) = 0 :=
          (auxGraph G c L s).toInstance.dist_self (zVert G s)
        simpa only [h0, zero_add] using h1
      | some j =>
        have hj_eq : (allStates G s)[j] = (v, y) :=
          (stateTable_eq_some_iff G s v y j).mp htbl
        have hpu_j : (bfs G s).parent (allStates G s)[j].2 = some u := by
          rw [hj_eq]; exact hpu
        have hdist_j :
            dist (deleteEdge G.toDigraph (u, (allStates G s)[j].2)) s (allStates G s)[j].1 =
              ((d - w : ℕ) : ℕ∞) := by
          rw [hj_eq]; exact hdist_sv
        exact ih (d - w) (by omega) j u hpu_j hdist_j
    calc
      (auxGraph G c L s).dist (zVert G s) (stateVert G s i)
          ≤ (auxGraph G c L s).dist (zVert G s) (predVert G s (stateTable G s) v y) + (w : ℕ∞) :=
            htri
      _ ≤ ((d - w : ℕ) : ℕ∞) + (w : ℕ∞) := add_le_add hpred_le le_rfl
      _ = (d : ℕ∞) := by rw [← Nat.cast_add, Nat.sub_add_cancel hwd]

/-- **Lemma 6 (`lem:correctness`, `arXiv:2608.16615`, L477–479):** With probability at least
`1 - n^{-(c+1)}` (and hence `≥ 1 - n^{-c}`), `dist_{H_s}(z_s, q_{t, e}) = dist_{G \ e}(s, t)`
holds for every source `s ∈ S` and every state `(t, e)` simultaneously. -/
theorem auxGraph_correctness_whp {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
        {L | ∀ s ∈ S, ∀ (i : Fin (allStates G s).length) (u : Fin n),
          (bfs G s).parent (allStates G s)[i].2 = some u →
            (auxGraph G c L s).dist (zVert G s) (stateVert G s i) =
              dist (deleteEdge G.toDigraph (u, (allStates G s)[i].2)) s
                (allStates G s)[i].1}).toReal :=
  (far_state_decomposition_whp G hc hn S hS).trans
    (toOuterMeasure_toReal_mono _ fun _ hL _ hs i _ hpu =>
      auxGraph_dist_eq_of_farEvent G hc hn hS hL hs i hpu)

/-! ### Lemma 7 (`lem:edge-count`): Auxiliary Graph Edge-Count and Scan-Work Bound -/

/-- Helper: summing a constant over a filtered list equals the filtered length times the
constant. -/
private theorem sum_map_ite_const {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (val : ℕ) :
    (l.map fun x => if P x then val else 0).sum =
      (l.filter fun x => decide (P x)).length * val := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hx : P x
    · rw [ite_eq_left hx, decide_eq_true hx]
      simp only [↓reduceIte, List.length_cons, ih]
      ring
    · rw [ite_eq_right hx, decide_eq_false hx]
      simp only [Bool.false_eq_true, ↓reduceIte, ih, zero_add]

/-- **Lemma 7 deterministic bound on scan work (and hence edge count) under `LandmarkSizeEvent`
(`arXiv:2608.16615`, L528–546):** Under `L ∈ LandmarkSizeEvent c n σ`, for every source `s`,
`auxBuildScanWork G c L s ≤ (1 + (c + 6) + 2 (c + 6) (3 c + 7)) (m √(n / σ) + n²) (log₂ n)³`. -/
theorem auxBuildScanWork_le_of_sizeEvent {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) {L : LandmarkSample n σ}
    (hL : L ∈ LandmarkSizeEvent c n σ) (s : Fin n) :
    (auxBuildScanWork G c L s : ℝ) ≤
      (1 + (c + 6) + 2 * (c + 6) * (3 * c + 7)) *
        ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 3 := by
  have hlog : 1 ≤ Real.logb 2 (n : ℝ) := one_le_logb_two hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 0 < σ by omega)
  have hsqrt_ge1 : 1 ≤ Real.sqrt ((n : ℝ) / (σ : ℝ)) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    rw [one_le_div hσ_pos]
    exact_mod_cast hσn
  -- Step 1: bound near-state candidate count by `m * (Δ_0 + 1)`.
  have hnear_nat :
      ((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
          (G.inAdj p.1).length
        else 0).sum ≤
      G.numEdges * deltaCeil c n σ 0 := by
    rw [sum_allStates_map G s (fun t y =>
      if stateDistToTarget G s t y < deltaCeil c n σ 0 then (G.inAdj t).length else 0)]
    have ht_le (t : Fin n) :
        ((treeHeads G s t).map fun y =>
          if stateDistToTarget G s t y < deltaCeil c n σ 0 then (G.inAdj t).length else 0).sum ≤
        (G.inAdj t).length * deltaCeil c n σ 0 := by
      have hcnt := card_treeHeads_dist_interval_le G s t 0 (deltaCeil c n σ 0)
      have hmap := sum_map_ite_const (treeHeads G s t)
        (fun y => stateDistToTarget G s t y < deltaCeil c n σ 0) (G.inAdj t).length
      have hfilt_eq :
          ((treeHeads G s t).filter fun y =>
            decide (stateDistToTarget G s t y < deltaCeil c n σ 0)) =
          ((treeHeads G s t).filter fun y =>
            decide (0 ≤ stateDistToTarget G s t y ∧
              stateDistToTarget G s t y < deltaCeil c n σ 0)) := by
        simp
      rw [hmap, hfilt_eq, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by simpa using hcnt)
    calc
      ∑ t : Fin n, ((treeHeads G s t).map fun y =>
          if stateDistToTarget G s t y < deltaCeil c n σ 0 then (G.inAdj t).length else 0).sum
          ≤ ∑ t : Fin n, (G.inAdj t).length * deltaCeil c n σ 0 :=
            Finset.sum_le_sum fun t _ => ht_le t
      _ = (∑ t : Fin n, G.indeg t) * deltaCeil c n σ 0 := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun t _ => (G.indeg_eq t).symm
      _ = G.numEdges * deltaCeil c n σ 0 := by rw [G.sum_indeg_eq_numEdges]
  have hceil0_le : (deltaCeil c n σ 0 : ℝ) ≤ (c + 6) * Real.sqrt ((n : ℝ) / (σ : ℝ)) *
      Real.logb 2 (n : ℝ) := by
    have hlt : (deltaCeil c n σ 0 : ℝ) < delta c n σ 0 + 1 :=
      Nat.ceil_lt_add_one (delta_pos hc hn hσ 0).le
    have h1 : 1 ≤ Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ) := by nlinarith
    rw [delta_eq] at hlt
    simp only [pow_zero, mul_one] at hlt
    linarith
  have hnear_real :
      (((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
          (G.inAdj p.1).length
        else 0).sum : ℝ) ≤
      (c + 6) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ))) * Real.logb 2 (n : ℝ) := by
    have h1 : (((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
          (G.inAdj p.1).length
        else 0).sum : ℝ) ≤ (G.numEdges : ℝ) * (deltaCeil c n σ 0 : ℝ) := by
      exact_mod_cast hnear_nat
    have h2 := mul_le_mul_of_nonneg_left hceil0_le (Nat.cast_nonneg G.numEdges)
    linarith
  -- Step 2: bound far-state candidate count by `∑ t, ∑ k, (Δ_k + 1) * |L_k|`.
  have hfar_nat :
      ((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        ((List.finRange (maxLevel n σ + 1)).map fun k =>
          if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
              stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
            (landmarkList L k).length
          else 0).sum).sum ≤
      n * ∑ k : Fin (maxLevel n σ + 1),
        (deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1) * (landmarkSet L k).card := by
    rw [sum_allStates_map G s (fun t y =>
      ((List.finRange (maxLevel n σ + 1)).map fun k =>
        if deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
            stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1) then
          (landmarkList L k).length
        else 0).sum)]
    have ht_far (t : Fin n) :
        ((treeHeads G s t).map fun y =>
          ((List.finRange (maxLevel n σ + 1)).map fun k =>
            if deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
                stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1) then
              (landmarkList L k).length
            else 0).sum).sum ≤
        ∑ k : Fin (maxLevel n σ + 1),
          (deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1) * (landmarkSet L k).card := by
      have hcomm :
          ((treeHeads G s t).map fun y =>
            ((List.finRange (maxLevel n σ + 1)).map fun k =>
              if deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
                  stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1) then
                (landmarkList L k).length
              else 0).sum).sum =
          ∑ k : Fin (maxLevel n σ + 1),
            ((treeHeads G s t).map fun y =>
              if deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
                  stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1) then
                (landmarkList L k).length
              else 0).sum := by
        induction (treeHeads G s t) with
        | nil => simp
        | cons y ys ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rw [← Fin.sum_univ_def, ← Finset.sum_add_distrib]
      rw [hcomm]
      refine Finset.sum_le_sum fun k _ => ?_
      have hcnt := card_treeHeads_dist_interval_le G s t (deltaCeil c n σ k.1)
        (deltaCeil c n σ (k.1 + 1))
      have hmap := sum_map_ite_const (treeHeads G s t)
        (fun y => deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
          stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1))
        (landmarkList L k).length
      rw [hmap, length_landmarkList]
      exact Nat.mul_le_mul_right _ hcnt
    calc
      ∑ t : Fin n, ((treeHeads G s t).map fun y =>
          ((List.finRange (maxLevel n σ + 1)).map fun k =>
            if deltaCeil c n σ k.1 ≤ stateDistToTarget G s t y ∧
                stateDistToTarget G s t y < deltaCeil c n σ (k.1 + 1) then
              (landmarkList L k).length
            else 0).sum).sum
          ≤ ∑ _t : Fin n, ∑ k : Fin (maxLevel n σ + 1),
              (deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1) * (landmarkSet L k).card :=
            Finset.sum_le_sum fun t _ => ht_far t
      _ = n * ∑ k : Fin (maxLevel n σ + 1),
            (deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1) * (landmarkSet L k).card := by
            simp [Finset.sum_const]
  have hterm_far (k : Fin (maxLevel n σ + 1)) :
      ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) * ((landmarkSet L k).card : ℝ) ≤
        (c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
    have hdiff_le :
        ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) ≤
          (c + 6) * (2 : ℝ) ^ k.1 * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ) := by
      have hmono : deltaCeil c n σ k.1 ≤ deltaCeil c n σ (k.1 + 1) :=
        Nat.ceil_mono ((delta_strictMono hc hn hσ).monotone (Nat.le_succ k.1))
      rw [Nat.cast_sub hmono]
      have hhi : (deltaCeil c n σ (k.1 + 1) : ℝ) < delta c n σ (k.1 + 1) + 1 :=
        Nat.ceil_lt_add_one (delta_pos hc hn hσ (k.1 + 1)).le
      have hlo : delta c n σ k.1 ≤ (deltaCeil c n σ k.1 : ℝ) := Nat.le_ceil _
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 := one_le_pow₀ (by norm_num)
      have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.1 * Real.sqrt ((n : ℝ) / (σ : ℝ)) *
          Real.logb 2 (n : ℝ) := by
        have : 1 ≤ (2 : ℝ) ^ k.1 * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by nlinarith
        nlinarith
      rw [delta_succ] at hhi
      have hdelta_eq :
          delta c n σ k.1 =
            (c + 5) * ((2 : ℝ) ^ k.1 * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ)) := by
        rw [delta_eq]; ring
      linarith
    have hLk := LandmarkSizeEvent.card_le hL k
    have hsqrt_prod :
        Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.sqrt ((σ : ℝ) * (n : ℝ)) = (n : ℝ) := by
      rw [← Real.sqrt_mul (by positivity),
        show (n : ℝ) / (σ : ℝ) * ((σ : ℝ) * (n : ℝ)) = (n : ℝ) ^ 2 by field_simp,
        Real.sqrt_sq hn_pos.le]
    have h2ne : (2 : ℝ) ^ k.1 ≠ 0 := by positivity
    calc
      ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) * ((landmarkSet L k).card : ℝ)
          ≤ ((c + 6) * (2 : ℝ) ^ k.1 * Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.logb 2 (n : ℝ)) *
              ((3 * c + 7) * Real.sqrt ((σ : ℝ) * (n : ℝ)) * Real.logb 2 (n : ℝ) /
                (2 : ℝ) ^ k.1) :=
            mul_le_mul hdiff_le hLk (Nat.cast_nonneg _) (by positivity)
      _ = (c + 6) * (3 * c + 7) * ((2 : ℝ) ^ k.1 / (2 : ℝ) ^ k.1) *
            (Real.sqrt ((n : ℝ) / (σ : ℝ)) * Real.sqrt ((σ : ℝ) * (n : ℝ))) *
            (Real.logb 2 (n : ℝ)) ^ 2 := by ring
      _ = (c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
            rw [div_self h2ne, hsqrt_prod]; ring
  have hfar_real :
      (((List.finRange (allStates G s).length).map fun i =>
        let p := (allStates G s)[i]
        ((List.finRange (maxLevel n σ + 1)).map fun k =>
          if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
              stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
            (landmarkList L k).length
          else 0).sum).sum : ℝ) ≤
      2 * (c + 6) * (3 * c + 7) * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by
    have h1 :
        (((List.finRange (allStates G s).length).map fun i =>
          let p := (allStates G s)[i]
          ((List.finRange (maxLevel n σ + 1)).map fun k =>
            if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
                stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
              (landmarkList L k).length
            else 0).sum).sum : ℝ) ≤
        (n : ℝ) * ∑ k : Fin (maxLevel n σ + 1),
          ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) *
            ((landmarkSet L k).card : ℝ) := by
      exact_mod_cast hfar_nat
    have h2 :
        ∑ k : Fin (maxLevel n σ + 1),
          ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) *
            ((landmarkSet L k).card : ℝ) ≤
        ((maxLevel n σ + 1 : ℕ) : ℝ) *
          ((c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
      calc
        ∑ k : Fin (maxLevel n σ + 1),
            ((deltaCeil c n σ (k.1 + 1) - deltaCeil c n σ k.1 : ℕ) : ℝ) *
              ((landmarkSet L k).card : ℝ)
            ≤ ∑ _k : Fin (maxLevel n σ + 1),
                ((c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) :=
              Finset.sum_le_sum fun k _ => hterm_far k
        _ = ((maxLevel n σ + 1 : ℕ) : ℝ) *
              ((c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hlev := maxLevel_add_one_le_two_mul_logb hn hσ hσn
    have hfac_nonneg : 0 ≤ (c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
      positivity
    calc
      _ ≤ (n : ℝ) * (((maxLevel n σ + 1 : ℕ) : ℝ) *
            ((c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hn_pos.le)
      _ ≤ (n : ℝ) * ((2 * Real.logb 2 (n : ℝ)) *
            ((c + 6) * (3 * c + 7) * (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlev hfac_nonneg) hn_pos.le
      _ = 2 * (c + 6) * (3 * c + 7) * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by ring
  -- Step 3: combine base (`n ≤ n²`), near, and far bounds.
  have hlog_le_cube : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 3 := by
    have hsq : 1 ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have h1_le_cube : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 3 := by linarith
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hbase_le : (n : ℝ) ≤
      1 * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 3 := by
    have hnonneg : 0 ≤ (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by positivity
    have hsum : (n : ℝ) ≤ (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2 := by
      linarith
    nlinarith
  have hnear_le2 :
      (c + 6) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ))) * Real.logb 2 (n : ℝ) ≤
      (c + 6) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 3 := by
    have hm_nonneg : 0 ≤ (G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) := by positivity
    have h1 : (c + 6) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ))) * Real.logb 2 (n : ℝ) ≤
        (c + 6) * ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ))) *
          (Real.logb 2 (n : ℝ)) ^ 3 := by
      gcongr
    have h2 : 0 ≤ (c + 6) * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 3 := by positivity
    linarith
  have hfar_le2 :
      2 * (c + 6) * (3 * c + 7) * (n : ℝ) ^ 2 * (Real.logb 2 (n : ℝ)) ^ 3 ≤
      2 * (c + 6) * (3 * c + 7) *
        ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 3 := by
    have h1 : 0 ≤ 2 * (c + 6) * (3 * c + 7) *
        ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ))) * (Real.logb 2 (n : ℝ)) ^ 3 := by
      positivity
    linarith
  have hunfold :
      (auxBuildScanWork G c L s : ℝ) =
        (n : ℝ) +
        (((List.finRange (allStates G s).length).map fun i =>
          let p := (allStates G s)[i]
          if stateDistToTarget G s p.1 p.2 < deltaCeil c n σ 0 then
            (G.inAdj p.1).length
          else 0).sum : ℝ) +
        (((List.finRange (allStates G s).length).map fun i =>
          let p := (allStates G s)[i]
          ((List.finRange (maxLevel n σ + 1)).map fun k =>
            if deltaCeil c n σ k.1 ≤ stateDistToTarget G s p.1 p.2 ∧
                stateDistToTarget G s p.1 p.2 < deltaCeil c n σ (k.1 + 1) then
              (landmarkList L k).length
            else 0).sum).sum : ℝ) := by
    unfold auxBuildScanWork
    push_cast
    rfl
  rw [hunfold]
  linarith

/-- Deterministic edge-count bound under `LandmarkSizeEvent` (Lemma 7, `lem:edge-count`). -/
theorem auxGraph_edge_count_of_sizeEvent {n σ : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hσ : 1 ≤ σ) (hσn : σ ≤ n) {L : LandmarkSample n σ}
    (hL : L ∈ LandmarkSizeEvent c n σ) (s : Fin n) :
    ((auxGraph G c L s).m : ℝ) ≤
      (1 + (c + 6) + 2 * (c + 6) * (3 * c + 7)) *
        ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (σ : ℝ)) + (n : ℝ) ^ 2) *
        (Real.logb 2 (n : ℝ)) ^ 3 :=
  (Nat.cast_le.mpr (auxGraph_m_le_scanWork G c L s)).trans
    (auxBuildScanWork_le_of_sizeEvent G hc hn hσ hσn hL s)

/-- **Lemma 7 (`lem:edge-count`, `arXiv:2608.16615`, L524–526):** With probability at least
`1 - n^{-(c+1)}` (and hence `≥ 1 - n^{-c}`), the number of edges of `H_s` is
`Õ(m √(n / σ) + n²)` for every source `s ∈ S` simultaneously. -/
theorem auxGraph_edge_count_whp {n : ℕ} (G : AdjDigraph n) {c : ℝ} (hc : 0 ≤ c)
    (hn : 2 ≤ n) (S : Finset (Fin n)) (hS : 1 ≤ S.card) :
    1 - (n : ℝ) ^ (-(c + 1)) ≤
      ((landmarkPMF n S.card hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).toOuterMeasure
        {L | ∀ s ∈ S, ((auxGraph G c L s).m : ℝ) ≤
          (1 + (c + 6) + 2 * (c + 6) * (3 * c + 7)) *
            ((G.numEdges : ℝ) * Real.sqrt ((n : ℝ) / (S.card : ℝ)) + (n : ℝ) ^ 2) *
            (Real.logb 2 (n : ℝ)) ^ 3}).toReal :=
  (landmark_size_whp hc hn hS (S.card_le_univ.trans_eq (Fintype.card_fin n))).trans
    (toOuterMeasure_toReal_mono _ fun _ hL s _ =>
      auxGraph_edge_count_of_sizeEvent G hc hn hS
        (S.card_le_univ.trans_eq (Fintype.card_fin n)) hL s)

end Papers.arxiv_2608_16615
