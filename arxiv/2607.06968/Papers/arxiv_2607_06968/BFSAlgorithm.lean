module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Chiu, David Eppstein, Michael T.
   Goodrich, Songyu Liu, "Layer-Respecting Linear Graph Layouts", arXiv:2607.06968,
   https://arxiv.org/abs/2607.06968. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2607_06968.Layering

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Breadth-First Search Algorithm and Time Complexity (Lemma 2)

This module formalizes an adjacency-list breadth-first search (BFS) algorithm instrumented in
`Cslib.Algorithms.Lean.TimeM` and proves its exact distance correctness and `O(bfsw(G) * |V|)`
time complexity from Section 2.1 of Chiu, Eppstein, Goodrich, and Liu,
*Layer-Respecting Linear Graph Layouts* (`arXiv:2607.06968`,
`main.tex`).

## Cost Model

All computations are tracked in `Cslib.Algorithms.Lean.TimeM ℕ`:
- Initializing each entry of the distance table costs `1` tick.
- Each frontier vertex dequeue and each loop-termination check costs `1` tick.
- Each adjacency-list neighbor lookup costs `1` tick, plus `1` tick if the neighbor is newly
  discovered and pushed onto the next frontier.

## Main definitions

- `AdjListSpec`: specification of a duplicate-free adjacency-list representation of a simple graph
  on `Fin n`.
- `bfsDistancesM`: layer-by-layer frontier BFS computing shortest-path distances from a root `r`
  in `TimeM ℕ`.

## Main results

- `bfsDistancesM_ret_eq`: exact correctness of `bfsDistancesM` for all vertices.
- `bfsDistancesM_time_le`: explicit `O(n + |E|)` potential-function runtime bound.
- `lemma_bfs_time_complexity` (Section 2.1, Lemma 2, `main.tex:337-340`):
  there exists a universal constant `C` such that BFS runs in time at most `C * (bfsWidth G * n)`
  for every nonempty finite graph `G` on `Fin n` given by adjacency lists.
-/

public section

namespace Papers.arxiv_2607_06968

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM

section AdjList

/-- Specification of a duplicate-free adjacency-list representation `adj` of a simple graph `G`
on `Fin n`. -/
def AdjListSpec {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)) : Prop :=
  ∀ u : Fin n, (adj u).Nodup ∧ ∀ v : Fin n, v ∈ adj u ↔ G.Adj u v

theorem AdjListSpec.nodup {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (h : AdjListSpec G adj) (u : Fin n) : (adj u).Nodup :=
  (h u).1

theorem AdjListSpec.mem_iff {n : ℕ} {G : SimpleGraph (Fin n)} {adj : Fin n → List (Fin n)}
    (h : AdjListSpec G adj) (u v : Fin n) : v ∈ adj u ↔ G.Adj u v :=
  (h u).2 v

theorem AdjListSpec.length_eq_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (h : AdjListSpec G adj) (u : Fin n) :
    (adj u).length = G.degree u := by
  have hfin : (adj u).toFinset = G.neighborFinset u := by
    ext v
    simp only [List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    exact h.mem_iff u v
  rw [← G.card_neighborFinset_eq_degree, ← hfin, List.toFinset_card_of_nodup (h.nodup u)]

theorem AdjListSpec.sum_length_eq_two_mul_card_edgeFinset {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (h : AdjListSpec G adj) :
    ∑ u : Fin n, (adj u).length = 2 * G.edgeFinset.card := by
  simp_rw [h.length_eq_degree]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges G

/-- Canonical adjacency list of a decidable simple graph on `Fin n`. -/
def canonicalAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → List (Fin n) :=
  fun u ↦ (List.finRange n).filter (fun v ↦ decide (G.Adj u v))

theorem adjListSpec_canonicalAdjList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    AdjListSpec G (canonicalAdjList G) := by
  intro u
  constructor
  · exact (List.nodup_finRange n).filter _
  · intro v
    simp [canonicalAdjList]

end AdjList

section BFSImplementation

/-- Initialize an `n`-entry distance table to `none`, charging `1` tick per vertex. -/
def initDistTableM (n : ℕ) : ℕ → TimeM ℕ (Fin n → Option ℕ)
  | 0 => pure (fun _ ↦ none)
  | k + 1 => do
      ✓ (initDistTableM n k)

private lemma initDistTableM_ret (n k : ℕ) :
    (initDistTableM n k).ret = fun _ ↦ none := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [initDistTableM] using ih

private lemma initDistTableM_time (n k : ℕ) :
    (initDistTableM n k).time = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [initDistTableM, time_bind, time_tick, ih]
      omega

/-- Scan a neighbor list `nbrs`, marking any unvisited vertex at distance `d` and pushing it onto
`nextLayer`. -/
def scanNeighborsM {n : ℕ} (d : ℕ) :
    List (Fin n) → (Fin n → Option ℕ) → List (Fin n) →
      TimeM ℕ ((Fin n → Option ℕ) × List (Fin n))
  | [], dist, nextLayer => do ✓ (pure (dist, nextLayer))
  | w :: ws, dist, nextLayer => do
      ✓ (match dist w with
        | none => do
            ✓ (scanNeighborsM d ws (fun x ↦ if x = w then some d else dist x) (w :: nextLayer))
        | some _ =>
            scanNeighborsM d ws dist nextLayer)

private lemma scanNeighborsM_time_le {n : ℕ} (d : ℕ) (nbrs : List (Fin n))
    (dist : Fin n → Option ℕ) (nextLayer : List (Fin n)) :
    (scanNeighborsM d nbrs dist nextLayer).time ≤ 1 + 2 * nbrs.length := by
  induction nbrs generalizing dist nextLayer with
  | nil =>
      simp [scanNeighborsM]
  | cons w ws ih =>
      simp only [scanNeighborsM, List.length_cons, time_bind, time_tick]
      cases h : dist w with
      | none =>
          simp only [time_bind, time_tick]
          have hih := ih (fun x ↦ if x = w then some d else dist x) (w :: nextLayer)
          omega
      | some k =>
          dsimp only
          have hih := ih dist nextLayer
          omega

private lemma scanNeighborsM_spec {n : ℕ} (d : ℕ) (nbrs : List (Fin n))
    (dist : Fin n → Option ℕ) (nextLayer : List (Fin n))
    (hnodup : nextLayer.Nodup) (hmem_dist : ∀ x ∈ nextLayer, dist x = some d) :
    let res := (scanNeighborsM d nbrs dist nextLayer).ret
    res.2.Nodup ∧
    (∀ x ∈ res.2, res.1 x = some d) ∧
    (∀ x, ∀ k, dist x = some k → res.1 x = some k) ∧
    (∀ x, res.1 x = none ↔ dist x = none ∧ x ∉ nbrs) ∧
    (∀ x, x ∈ res.2 ↔ x ∈ nextLayer ∨ (dist x = none ∧ x ∈ nbrs)) ∧
    (∀ x, dist x = none → x ∈ nbrs → res.1 x = some d) := by
  induction nbrs generalizing dist nextLayer with
  | nil =>
      refine ⟨hnodup, hmem_dist, fun _ _ h ↦ h, fun _ ↦ by simp [scanNeighborsM],
        fun _ ↦ by simp [scanNeighborsM], fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons w ws ih =>
      simp only [scanNeighborsM, ret_bind]
      cases hw : dist w with
      | none =>
          simp only [ret_bind]
          let dist₁ : Fin n → Option ℕ := fun x ↦ if x = w then some d else dist x
          have hw_not_mem : w ∉ nextLayer := fun hm ↦ by
            have := hmem_dist w hm
            rw [hw] at this
            cases this
          have hnodup₁ : (w :: nextLayer).Nodup := List.nodup_cons.mpr ⟨hw_not_mem, hnodup⟩
          have hmem_dist₁ : ∀ x ∈ w :: nextLayer, dist₁ x = some d := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · simp [dist₁]
            · have hne : x ≠ w := fun h ↦ hw_not_mem (h ▸ hx')
              simp [dist₁, hne, hmem_dist x hx']
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih dist₁ (w :: nextLayer) hnodup₁ hmem_dist₁
          refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
          · intro x k hxk
            have hne : x ≠ w := fun h ↦ by subst h; rw [hw] at hxk; cases hxk
            exact h3 x k (by simp [dist₁, hne, hxk])
          · intro x
            rw [h4 x]
            by_cases hxw : x = w
            · subst hxw; simp [dist₁]
            · simp [dist₁, hxw]
          · intro x
            rw [h5 x]
            by_cases hxw : x = w
            · subst hxw; simp [dist₁, hw]
            · simp [dist₁, hxw]
          · intro x hx_none hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · exact h3 x d (by simp [dist₁])
            · by_cases hxw : x = w
              · subst hxw; exact h3 x d (by simp [dist₁])
              · exact h6 x (by simp [dist₁, hxw, hx_none]) hx'
      | some kw =>
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih dist nextLayer hnodup hmem_dist
          refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
          · intro x
            rw [h4 x]
            by_cases hxw : x = w
            · subst hxw; simp [hw]
            · simp [hxw]
          · intro x
            rw [h5 x]
            by_cases hxw : x = w
            · subst hxw; simp [hw]
            · simp [hxw]
          · intro x hx_none hx_mem
            rcases List.mem_cons.mp hx_mem with rfl | hx'
            · rw [hw] at hx_none; exact False.elim (Option.some_ne_none _ hx_none)
            · exact h6 x hx_none hx'

/-- Expand an entire BFS frontier at distance `d - 1`, returning the updated distance table and the
duplicate-free list of newly discovered vertices at distance `d`. -/
def expandLayerM {n : ℕ} (adj : Fin n → List (Fin n)) (d : ℕ) :
    List (Fin n) → (Fin n → Option ℕ) → List (Fin n) →
      TimeM ℕ ((Fin n → Option ℕ) × List (Fin n))
  | [], dist, nextLayer => do ✓ (pure (dist, nextLayer))
  | u :: us, dist, nextLayer => do
      ✓ (do
        let (dist₁, next₁) ← scanNeighborsM d (adj u) dist nextLayer
        expandLayerM adj d us dist₁ next₁)

private lemma expandLayerM_time_le {n : ℕ} (adj : Fin n → List (Fin n)) (d : ℕ)
    (frontier : List (Fin n)) (dist : Fin n → Option ℕ) (nextLayer : List (Fin n)) :
    (expandLayerM adj d frontier dist nextLayer).time ≤
      1 + 2 * frontier.length + 2 * (frontier.map (fun u ↦ (adj u).length)).sum := by
  induction frontier generalizing dist nextLayer with
  | nil =>
      simp [expandLayerM]
  | cons u us ih =>
      simp only [expandLayerM, List.length_cons, List.map_cons, List.sum_cons,
        time_bind, time_tick]
      have hscan := scanNeighborsM_time_le d (adj u) dist nextLayer
      have hih := ih (scanNeighborsM d (adj u) dist nextLayer).ret.1
        (scanNeighborsM d (adj u) dist nextLayer).ret.2
      omega

private lemma expandLayerM_spec {n : ℕ} (adj : Fin n → List (Fin n)) (d : ℕ)
    (frontier : List (Fin n)) (dist : Fin n → Option ℕ) (nextLayer : List (Fin n))
    (hnodup : nextLayer.Nodup) (hmem_dist : ∀ x ∈ nextLayer, dist x = some d) :
    let res := (expandLayerM adj d frontier dist nextLayer).ret
    res.2.Nodup ∧
    (∀ x ∈ res.2, res.1 x = some d) ∧
    (∀ x, ∀ k, dist x = some k → res.1 x = some k) ∧
    (∀ x, res.1 x = none ↔ dist x = none ∧ ∀ u ∈ frontier, x ∉ adj u) ∧
    (∀ x, x ∈ res.2 ↔ x ∈ nextLayer ∨ (dist x = none ∧ ∃ u ∈ frontier, x ∈ adj u)) ∧
    (∀ x, dist x = none → (∃ u ∈ frontier, x ∈ adj u) → res.1 x = some d) := by
  induction frontier generalizing dist nextLayer with
  | nil =>
      refine ⟨hnodup, hmem_dist, fun _ _ h ↦ h, fun _ ↦ by simp [expandLayerM],
        fun _ ↦ by simp [expandLayerM], fun _ _ ⟨_, h, _⟩ ↦ False.elim (List.not_mem_nil h)⟩
  | cons u us ih =>
      simp only [expandLayerM, ret_bind]
      set r₁ := (scanNeighborsM d (adj u) dist nextLayer).ret
      obtain ⟨hn₁, hd₁, hpres₁, hnone₁, hmem₁, hset₁⟩ :=
        scanNeighborsM_spec d (adj u) dist nextLayer hnodup hmem_dist
      obtain ⟨hn₂, hd₂, hpres₂, hnone₂, hmem₂, hset₂⟩ := ih r₁.1 r₁.2 hn₁ hd₁
      refine ⟨hn₂, hd₂, ?_, ?_, ?_, ?_⟩
      · intro x k hxk
        exact hpres₂ x k (hpres₁ x k hxk)
      · intro x
        rw [hnone₂ x, hnone₁ x]
        simp only [List.mem_cons, forall_eq_or_imp, and_assoc]
      · intro x
        rw [hmem₂ x, hmem₁ x, hnone₁ x]
        constructor
        · rintro ((hxn | ⟨hxn, hxu⟩) | ⟨⟨hxn, _⟩, v, hv, hxv⟩)
          · exact Or.inl hxn
          · exact Or.inr ⟨hxn, u, List.mem_cons_self, hxu⟩
          · exact Or.inr ⟨hxn, v, List.mem_cons_of_mem u hv, hxv⟩
        · rintro (hxn | ⟨hxn, v, hv, hxv⟩)
          · exact Or.inl (Or.inl hxn)
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact Or.inl (Or.inr ⟨hxn, hxv⟩)
            · by_cases hxu : x ∈ adj u
              · exact Or.inl (Or.inr ⟨hxn, hxu⟩)
              · exact Or.inr ⟨⟨hxn, hxu⟩, v, hv', hxv⟩
      · intro x hx_none ⟨v, hv, hxv⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hpres₂ x d (hset₁ x hx_none hxv)
        · by_cases hxu : x ∈ adj u
          · exact hpres₂ x d (hset₁ x hx_none hxu)
          · exact hset₂ x ((hnone₁ x).mpr ⟨hx_none, hxu⟩) ⟨v, hv', hxv⟩

/-- Bounded-fuel layer-by-layer BFS loop. -/
def bfsLoopM {n : ℕ} (adj : Fin n → List (Fin n)) :
    ℕ → ℕ → List (Fin n) → (Fin n → Option ℕ) → TimeM ℕ (Fin n → Option ℕ)
  | 0, _, _, dist => do ✓ (pure dist)
  | _, _, [], dist => do ✓ (pure dist)
  | fuel + 1, d, u :: us, dist => do
      ✓ (do
        let (dist', nextLayer) ← expandLayerM adj (d + 1) (u :: us) dist []
        bfsLoopM adj fuel (d + 1) nextLayer dist')

/-- Adjacency-list BFS starting at vertex `r : Fin n`, returning the shortest-path distance table
`Fin n → Option ℕ` in `TimeM ℕ`. -/
def bfsDistancesM {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n) :
    TimeM ℕ (Fin n → Option ℕ) := do
  let dist₀ ← initDistTableM n n
  ✓ (bfsLoopM adj n 0 [r] (fun x ↦ if x = r then some 0 else dist₀ x))

private lemma bfsLoopM_time_potential {n : ℕ} (adj : Fin n → List (Fin n)) :
    ∀ (fuel d : ℕ) (frontier : List (Fin n)) (dist : Fin n → Option ℕ),
      frontier.Nodup → (∀ x ∈ frontier, dist x ≠ none) →
      (bfsLoopM adj fuel d frontier dist).time ≤
        1 + ∑ u ∈ Finset.univ.filter (fun x ↦ dist x = none ∨ x ∈ frontier),
          (4 + 2 * (adj u).length)
  | 0, _, _, _, _, _ => by
      simp [bfsLoopM]
  | fuel + 1, _, [], _, _, _ => by
      simp [bfsLoopM]
  | fuel + 1, d, u :: us, dist, hnodup, hvis => by
      simp only [bfsLoopM, time_bind, time_tick]
      set f := u :: us
      set r := (expandLayerM adj (d + 1) f dist []).ret
      have hexp_t := expandLayerM_time_le adj (d + 1) f dist []
      obtain ⟨hn', hd', _, hnone', hmem', _⟩ :=
        expandLayerM_spec adj (d + 1) f dist [] List.nodup_nil (by simp)
      have hvis' : ∀ x ∈ r.2, r.1 x ≠ none := fun x hx ↦ by
        rw [hd' x hx]; exact Option.some_ne_none _
      have hih := bfsLoopM_time_potential adj fuel (d + 1) r.2 r.1 hn' hvis'
      let S_rem : Finset (Fin n) := Finset.univ.filter (fun x ↦ dist x = none ∨ x ∈ f)
      let S_f : Finset (Fin n) := f.toFinset
      let S_next : Finset (Fin n) := Finset.univ.filter (fun x ↦ r.1 x = none ∨ x ∈ r.2)
      have hdisj : Disjoint S_f S_next := by
        rw [Finset.disjoint_left]
        intro x hxf hxnext
        simp only [S_f, List.mem_toFinset] at hxf
        simp only [S_next, Finset.mem_filter, Finset.mem_univ, true_and] at hxnext
        have hne : dist x ≠ none := hvis x hxf
        rcases hxnext with hnone | hm
        · exact hne ((hnone' x).mp hnone).1
        · rcases (hmem' x).mp hm with hnil | ⟨hx0, _⟩
          · exact List.not_mem_nil hnil
          · exact hne hx0
      have hsub : S_f ∪ S_next ⊆ S_rem := by
        intro x hx
        simp only [Finset.mem_union, S_f, List.mem_toFinset, S_next, S_rem, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx ⊢
        rcases hx with hxf | (hnone | hm)
        · exact Or.inr hxf
        · exact Or.inl ((hnone' x).mp hnone).1
        · rcases (hmem' x).mp hm with hnil | ⟨hx0, _⟩
          · exact False.elim (List.not_mem_nil hnil)
          · exact Or.inl hx0
      have hsum_f : ∑ x ∈ S_f, (4 + 2 * (adj x).length) =
          4 * f.length + 2 * (f.map (fun x ↦ (adj x).length)).sum := by
        rw [Finset.sum_add_distrib, Finset.sum_const, List.toFinset_card_of_nodup hnodup,
          smul_eq_mul, mul_comm f.length 4, ← Finset.mul_sum, List.sum_toFinset _ hnodup]
      have hsum_union : ∑ x ∈ S_f, (4 + 2 * (adj x).length) +
            ∑ x ∈ S_next, (4 + 2 * (adj x).length) ≤
          ∑ x ∈ S_rem, (4 + 2 * (adj x).length) := by
        rw [← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset hsub
      rw [hsum_f] at hsum_union
      dsimp only [S_rem, S_next] at hsum_union
      have hflen : 1 ≤ f.length := by simp [f]
      omega

/-- Exact potential-based runtime bound for `bfsDistancesM`: `O(|V| + |E|)`. -/
theorem bfsDistancesM_time_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (r : Fin n) :
    (bfsDistancesM adj r).time ≤ 5 * n + 2 + 4 * G.edgeFinset.card := by
  simp only [bfsDistancesM, time_bind, time_tick, initDistTableM_time, initDistTableM_ret]
  have hloop := bfsLoopM_time_potential adj n 0 [r] (fun x ↦ if x = r then some 0 else none)
    (List.nodup_singleton r) (by simp)
  have hsub : Finset.univ.filter
      (fun x : Fin n ↦ (if x = r then some 0 else none) = none ∨ x ∈ ([r] : List (Fin n))) ⊆
      Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun u : Fin n ↦ 4 + 2 * (adj u).length) hsub
  have hsum : ∑ u : Fin n, (4 + 2 * (adj u).length) = 4 * n + 4 * G.edgeFinset.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum, hadj.sum_length_eq_two_mul_card_edgeFinset]
    ring
  omega

private lemma exists_pred_dist_fin {n : ℕ} {G : SimpleGraph (Fin n)} {r w : Fin n} {k : ℕ}
    (hr : G.Reachable r w) (hdist : G.dist r w = k + 1) :
    ∃ u : Fin n, G.Reachable r u ∧ G.dist r u = k ∧ G.Adj u w := by
  have hr' : G.Reachable w r := hr.symm
  obtain ⟨p, hp⟩ := hr'.exists_walk_length_eq_dist
  rw [SimpleGraph.dist_comm] at hp
  cases p with
  | nil =>
      simp only [SimpleGraph.Walk.length_nil] at hp
      omega
  | cons hadj q =>
      rename_i u
      simp only [SimpleGraph.Walk.length_cons] at hp
      have hru : G.Reachable r u := q.reachable.symm
      have hle1 : G.dist r u ≤ k := by
        rw [SimpleGraph.dist_comm]
        have := SimpleGraph.dist_le q
        omega
      have hle2 : G.dist r w ≤ G.dist r u + 1 := by
        have htri := hru.dist_triangle_left w
        have h1 : G.dist u w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
        omega
      exact ⟨u, hru, by omega, hadj.symm⟩

private lemma bfsLoopM_correct_inv {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (r : Fin n) :
    ∀ (fuel d : ℕ) (frontier : List (Fin n)) (dist : Fin n → Option ℕ),
      (∀ x k, dist x = some k ↔ G.Reachable r x ∧ G.dist r x = k ∧ k ≤ d) →
      (∀ x, x ∈ frontier ↔ G.Reachable r x ∧ G.dist r x = d) →
      ∀ x k, (bfsLoopM adj fuel d frontier dist).ret x = some k ↔
        G.Reachable r x ∧ G.dist r x = k ∧ k ≤ d + fuel
  | 0, d, frontier, dist, hdist_inv, _ => by
      intro x k
      simp only [bfsLoopM, ret_bind, ret_pure, add_zero]
      exact hdist_inv x k
  | fuel + 1, d, [], dist, hdist_inv, hfront_inv => by
      intro x k
      simp only [bfsLoopM, ret_bind, ret_pure]
      rw [hdist_inv x k]
      constructor
      · rintro ⟨hr, hd, hle⟩; exact ⟨hr, hd, by omega⟩
      · rintro ⟨hr, hd, hle⟩
        refine ⟨hr, hd, ?_⟩
        by_contra hgt
        have hreach_d : ∃ y, G.Reachable r y ∧ G.dist r y = d := by
          suffices ∀ j (w : Fin n), G.Reachable r w → G.dist r w = j → d ≤ j →
              ∃ y, G.Reachable r y ∧ G.dist r y = d from this k x hr hd (by omega)
          intro j
          induction j with
          | zero =>
              intro w hrw hdw hdj
              exact ⟨w, hrw, by omega⟩
          | succ j ih =>
              intro w hrw hdw hdj
              by_cases heq : d = j + 1
              · exact ⟨w, hrw, by omega⟩
              · obtain ⟨u, hru, hdu, _⟩ := exists_pred_dist_fin hrw hdw
                exact ih u hru hdu (by omega)
        obtain ⟨y, hry, hdy⟩ := hreach_d
        have hy := (hfront_inv y).mpr ⟨hry, hdy⟩
        exact List.not_mem_nil hy
  | fuel + 1, d, u :: us, dist, hdist_inv, hfront_inv => by
      simp only [bfsLoopM, ret_bind]
      set f := u :: us
      set res := (expandLayerM adj (d + 1) f dist []).ret
      obtain ⟨_, _, hpres, hnone, hmem, hset⟩ :=
        expandLayerM_spec adj (d + 1) f dist [] List.nodup_nil (by simp)
      have hdist_none : ∀ x, dist x = none ↔ ¬ (G.Reachable r x ∧ G.dist r x ≤ d) := by
        intro x
        cases hdx : dist x with
        | none =>
            simp only [true_iff, not_and, not_le]
            intro hr
            by_contra hle
            have := (hdist_inv x (G.dist r x)).mpr ⟨hr, rfl, not_lt.mp hle⟩
            rw [hdx] at this
            cases this
        | some k =>
            simp only [Option.some_ne_none, false_iff, not_not]
            obtain ⟨hr, hdk, hle⟩ := (hdist_inv x k).mp hdx
            exact ⟨hr, by omega⟩
      have hnext_inv : ∀ x, x ∈ res.2 ↔ G.Reachable r x ∧ G.dist r x = d + 1 := by
        intro x
        rw [hmem x]
        simp only [List.not_mem_nil, false_or, hdist_none x]
        constructor
        · rintro ⟨hnot, v, hv, hxv⟩
          obtain ⟨hrv, hdv⟩ := (hfront_inv v).mp hv
          have hadj_vx : G.Adj v x := (hadj.mem_iff v x).mp hxv
          have hrx : G.Reachable r x := hrv.trans hadj_vx.reachable
          have hle : G.dist r x ≤ d + 1 := by
            have htri := hrv.dist_triangle_left x
            have h1 : G.dist v x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj_vx
            omega
          have hgt : ¬ G.dist r x ≤ d := fun h ↦ hnot ⟨hrx, h⟩
          exact ⟨hrx, by omega⟩
        · rintro ⟨hrx, hdx⟩
          refine ⟨fun ⟨_, hle⟩ ↦ by omega, ?_⟩
          obtain ⟨v, hrv, hdv, hadj_vx⟩ := exists_pred_dist_fin hrx hdx
          exact ⟨v, (hfront_inv v).mpr ⟨hrv, hdv⟩, (hadj.mem_iff v x).mpr hadj_vx⟩
      have hdist'_inv : ∀ x k, res.1 x = some k ↔ G.Reachable r x ∧ G.dist r x = k ∧ k ≤ d + 1 := by
        intro x k
        constructor
        · intro hxk
          cases hdx : dist x with
          | some k₀ =>
              have hsame := hpres x k₀ hdx
              rw [hsame] at hxk
              obtain rfl := Option.some.inj hxk
              obtain ⟨hr, hd, hle⟩ := (hdist_inv x k₀).mp hdx
              exact ⟨hr, hd, by omega⟩
          | none =>
              have hnot_none : res.1 x ≠ none := by rw [hxk]; exact Option.some_ne_none _
              have hex : ∃ v ∈ f, x ∈ adj v := by
                by_contra hall
                push Not at hall
                exact hnot_none ((hnone x).mpr ⟨hdx, hall⟩)
              have hval := hset x hdx hex
              rw [hval] at hxk
              cases hxk
              have hmx : x ∈ res.2 := (hmem x).mpr (Or.inr ⟨hdx, hex⟩)
              obtain ⟨hrx, hdx'⟩ := (hnext_inv x).mp hmx
              exact ⟨hrx, hdx', le_rfl⟩
        · rintro ⟨hrx, hdx, hle⟩
          by_cases hle' : k ≤ d
          · exact hpres x k ((hdist_inv x k).mpr ⟨hrx, hdx, hle'⟩)
          · have hk : k = d + 1 := by omega
            subst hk
            have hmx : x ∈ res.2 := (hnext_inv x).mpr ⟨hrx, hdx⟩
            rcases (hmem x).mp hmx with hnil | ⟨hx0, hex⟩
            · exact False.elim (List.not_mem_nil hnil)
            · exact hset x hx0 hex
      intro x k
      have hih := bfsLoopM_correct_inv hadj r fuel (d + 1) res.2 res.1 hdist'_inv hnext_inv x k
      simpa [add_assoc, add_comm, add_left_comm] using hih

/-- Exact correctness of `bfsDistancesM`: for every vertex `x`, `(bfsDistancesM adj r).ret x` is
`some k` if and only if `x` is reachable from `r` at shortest-path distance `k`. -/
theorem bfsDistancesM_ret_eq_some_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (r x : Fin n) (k : ℕ) :
    (bfsDistancesM adj r).ret x = some k ↔ G.Reachable r x ∧ G.dist r x = k := by
  simp only [bfsDistancesM, ret_bind, initDistTableM_ret]
  have hdist0 : ∀ y m, (if y = r then some 0 else none) = some m ↔
      G.Reachable r y ∧ G.dist r y = m ∧ m ≤ 0 := by
    intro y m
    by_cases hyr : y = r
    · subst hyr
      simp only [↓reduceIte, Option.some.injEq, SimpleGraph.Reachable.refl, SimpleGraph.dist_self,
        true_and]
      omega
    · simp only [hyr, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hr hdm hm0
      have : G.dist r y = 0 := by omega
      exact hyr ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp this).resolve_right
        (not_not.mpr hr)).symm
  have hfront0 : ∀ y, y ∈ ([r] : List (Fin n)) ↔ G.Reachable r y ∧ G.dist r y = 0 := by
    intro y
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨SimpleGraph.Reachable.refl y, SimpleGraph.dist_self⟩
    · rintro ⟨hr, hd⟩
      exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp hd).resolve_right
        (not_not.mpr hr)).symm
  rw [bfsLoopM_correct_inv hadj r n 0 [r] _ hdist0 hfront0 x k]
  constructor
  · rintro ⟨hr, hd, _⟩; exact ⟨hr, hd⟩
  · rintro ⟨hr, hd⟩
    have hlt : G.dist r x < Fintype.card (Fin n) := dist_lt_card_of_reachable G hr
    rw [Fintype.card_fin] at hlt
    exact ⟨hr, hd, by omega⟩

/-- For a connected graph, `bfsDistancesM` recovers `some (G.dist r x)` for every vertex `x`. -/
theorem bfsDistancesM_ret_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    {adj : Fin n → List (Fin n)} (hadj : AdjListSpec G adj) (hconn : G.Connected)
    (r x : Fin n) : (bfsDistancesM adj r).ret x = some (G.dist r x) :=
  (bfsDistancesM_ret_eq_some_iff hadj r x (G.dist r x)).mpr ⟨hconn r x, rfl⟩

/-- **Lemma 2** (`\label{lemma:bfs}`, `main.tex:337-340`): Breadth-first search runs in time
`O(bfsw(G) * |V|)`. Specifically, there exists a universal constant `C` such that for every
nonempty finite graph `G` on `Fin n` given by adjacency lists `adj` and every starting vertex `r`,
`bfsDistancesM adj r` computes exact shortest-path distances in time at most
`C * (bfsWidth G * n)`. -/
theorem lemma_bfs_time_complexity :
    ∃ C : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (adj : Fin n → List (Fin n)), AdjListSpec G adj → ∀ r : Fin n,
      (∀ x k, (bfsDistancesM adj r).ret x = some k ↔ G.Reachable r x ∧ G.dist r x = k) ∧
      (bfsDistancesM adj r).time ≤ C * (bfsWidth G * n) := by
  refine ⟨14, ?_⟩
  intro n G _ adj hadj r
  refine ⟨fun x k ↦ bfsDistancesM_ret_eq_some_iff hadj r x k, ?_⟩
  have hn : 1 ≤ n := Nat.succ_le_of_lt r.pos
  have : Nonempty (Fin n) := ⟨r⟩
  have hb : 1 ≤ bfsWidth G := one_le_bfsWidth G
  have ht := bfsDistancesM_time_le hadj r
  have hedge := (lemma_maxDegree_and_edgeCount_bfsWidth G).2.1
  rw [Fintype.card_fin] at hedge
  have h4e : 4 * G.edgeFinset.card ≤ 6 * (bfsWidth G * n) := by
    have h1 : 2 * (2 * G.edgeFinset.card) ≤ 2 * ((3 * bfsWidth G - 1) * n) :=
      Nat.mul_le_mul_left 2 hedge
    have h2 : (3 * bfsWidth G - 1) * n ≤ 3 * bfsWidth G * n :=
      Nat.mul_le_mul_right n (Nat.sub_le _ _)
    calc 4 * G.edgeFinset.card = 2 * (2 * G.edgeFinset.card) := by ring
      _ ≤ 2 * ((3 * bfsWidth G - 1) * n) := h1
      _ ≤ 2 * (3 * bfsWidth G * n) := Nat.mul_le_mul_left 2 h2
      _ = 6 * (bfsWidth G * n) := by ring
  have hbn : n ≤ bfsWidth G * n := Nat.le_mul_of_pos_left n (by omega)
  have h2 : 2 ≤ 2 * (bfsWidth G * n) := by
    have : 1 ≤ bfsWidth G * n := by omega
    omega
  omega

end BFSImplementation

end Papers.arxiv_2607_06968
