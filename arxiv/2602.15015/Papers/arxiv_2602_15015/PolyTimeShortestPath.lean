module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Integer Shortest Paths and Reachability

This module provides the indexed simple-graph representation `(k, edges)` on `Fin k`, exact
integer-weighted Bellman–Ford shortest-path and simple-path computation (`bellmanFord`),
all-pairs distances (`allPairsDist`), and connected-component reachability (`reachComponent`),
together with both exact mathematical specifications (bridged to `Defs.weightedDistReal`) and
`Turing.MultiTapeTM.ComputableInPolyTime` certificates.

## Main definitions

- `Papers.arxiv_2602_15015.EdgesValid`: canonical undirected edge-list invariant (`u < v < k`,
  no duplicates).
- `Papers.arxiv_2602_15015.indexedGraph`: simple graph on `Fin k` determined by `edges`.
- `Papers.arxiv_2602_15015.unnormEdgeLen` / `Papers.arxiv_2602_15015.normEdgeLen`: integer and
  normalized real edge-length functions induced by `L : List ℕ`.
- `Papers.arxiv_2602_15015.bellmanFord`: `k`-round integer Bellman–Ford returning distances and
  edge-index paths.
- `Papers.arxiv_2602_15015.allPairsDist`, `Papers.arxiv_2602_15015.reachComponent`:
  all-pairs shortest-path table and reachable vertex list.

## Main results

- `Papers.arxiv_2602_15015.weightedDistReal_normEdgeLen`: exact scaling between normalized real
  distances and integer distances.
- `Papers.arxiv_2602_15015.bellmanFord_spec`: exact reachability, distance equality, walk
  correspondence, and simplicity (`Nodup` for strictly positive edge weights).
- `Papers.arxiv_2602_15015.computableInPolyTime_bellmanFord`,
  `Papers.arxiv_2602_15015.computableInPolyTime_allPairsDist`,
  `Papers.arxiv_2602_15015.computableInPolyTime_reachComponent`: polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM

/-! ### Indexed graphs and integer edge-length carriers -/

section IndexedGraph

/-- Canonical undirected edge-list validity on vertex set `0, …, k - 1`: every pair `(u, v)` is
strictly ordered `u < v < k`, and the list has no duplicate edges. -/
def EdgesValid (k : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ edges, e.1 < e.2 ∧ e.2 < k) ∧ edges.Nodup

theorem EdgesValid.of_parts {k : ℕ} {edges : List (ℕ × ℕ)}
    (hlt : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < k) (hnd : edges.Nodup) : EdgesValid k edges :=
  ⟨hlt, hnd⟩

theorem EdgesValid.mem_lt {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {e : ℕ × ℕ} (he : e ∈ edges) : e.1 < e.2 ∧ e.2 < k :=
  hv.1 e he

theorem EdgesValid.nodup {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges) : edges.Nodup :=
  hv.2

/-- Simple graph on `Fin k` whose edges are the pairs listed in `edges` (in either direction). -/
def indexedGraph (k : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelIndexedGraph (k : ℕ) (edges : List (ℕ × ℕ)) :
    DecidableRel (indexedGraph k edges).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges)))

theorem indexedGraph_adj_iff (k : ℕ) (edges : List (ℕ × ℕ)) (u v : Fin k) :
    (indexedGraph k edges).Adj u v ↔ u ≠ v ∧ ((u.1, v.1) ∈ edges ∨ (v.1, u.1) ∈ edges) := by
  unfold indexedGraph; rfl

/-- Canonical ordered-pair lookup for an undirected pair `(u, v)` in `edges`. -/
def canonPair (u v : ℕ) : ℕ × ℕ := (min u v, max u v)

theorem canonPair_comm (u v : ℕ) : canonPair u v = canonPair v u := by
  simp [canonPair, min_comm, max_comm]

theorem canonPair_mem_iff {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (u v : Fin k) :
    canonPair u.1 v.1 ∈ edges ↔ (indexedGraph k edges).Adj u v := by
  rw [indexedGraph_adj_iff, canonPair]
  constructor
  · intro hmem
    have hlt := (hv.1 _ hmem).1
    have hne : u ≠ v := fun heq => by subst heq; exact lt_irrefl _ hlt
    rcases le_total u.1 v.1 with h | h
    · rw [min_eq_left h, max_eq_right h] at hmem
      exact ⟨hne, Or.inl hmem⟩
    · rw [min_eq_right h, max_eq_left h] at hmem
      exact ⟨hne, Or.inr hmem⟩
  · rintro ⟨hne, h | h⟩
    · have hlt := (hv.1 _ h).1
      rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact h
    · have hlt := (hv.1 _ h).1
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact h

/-- Unnormalized nonnegative real edge length on `indexedGraph k edges` reading the weight of edge
`s(u, v)` from `L` at index `edges.idxOf (min u v, max u v)`. -/
def unnormEdgeLen (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) :
    EdgeLength (indexedGraph k edges) where
  len := Sym2.lift ⟨fun u v => (L.getD (edges.idxOf (canonPair u.1 v.1)) 0 : ℝ),
    fun u v => by dsimp only; rw [canonPair_comm]⟩
  nonneg e := by
    induction e using Sym2.ind with
    | _ u v => exact Nat.cast_nonneg _

theorem unnormEdgeLen_apply (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (u v : Fin k) :
    (unnormEdgeLen k edges L).len s(u, v) =
      (L.getD (edges.idxOf (canonPair u.1 v.1)) 0 : ℝ) := by
  unfold unnormEdgeLen; rfl

theorem unnormEdgeLen_at_idx {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) {ei : ℕ} (hei : ei < edges.length)
    (hu : (edges.getD ei (0, 0)).1 < k) (hv' : (edges.getD ei (0, 0)).2 < k) :
    (unnormEdgeLen k edges L).len
      s(⟨(edges.getD ei (0, 0)).1, hu⟩, ⟨(edges.getD ei (0, 0)).2, hv'⟩) =
      (L.getD ei 0 : ℝ) := by
  rw [unnormEdgeLen_apply]
  have hget : edges.getD ei (0, 0) = edges[ei] := List.getD_eq_getElem edges (0, 0) hei
  have hmem : edges[ei] ∈ edges := List.getElem_mem hei
  have hlt : edges[ei].1 < edges[ei].2 := (hv.1 _ hmem).1
  have hcanon : canonPair (edges.getD ei (0, 0)).1 (edges.getD ei (0, 0)).2 = edges[ei] := by
    rw [hget, canonPair, min_eq_left hlt.le, max_eq_right hlt.le]
  rw [hcanon, List.Nodup.idxOf_getElem hv.2 ei hei]

/-- Endpoint `Sym2 (Fin k)` of the `ei`-th edge in `edges`, when `ei < edges.length`. -/
def edgeSym2OfIdx {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (ei : ℕ) (hei : ei < edges.length) : Sym2 (Fin k) :=
  let e := edges[ei]
  let h := hv.1 e (List.getElem_mem hei)
  s(⟨e.1, lt_trans h.1 h.2⟩, ⟨e.2, h.2⟩)

theorem edgeSym2OfIdx_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (ei : ℕ) (hei : ei < edges.length) (h1 : edges[ei].1 < k) (h2 : edges[ei].2 < k) :
    edgeSym2OfIdx hv ei hei = s(⟨edges[ei].1, h1⟩, ⟨edges[ei].2, h2⟩) := by
  unfold edgeSym2OfIdx; rfl

theorem unnormEdgeLen_edgeSym2OfIdx {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (ei : ℕ) (hei : ei < edges.length) :
    (unnormEdgeLen k edges L).len (edgeSym2OfIdx hv ei hei) = (L.getD ei 0 : ℝ) := by
  have hord := hv.1 _ (List.getElem_mem hei)
  rw [edgeSym2OfIdx_eq hv ei hei (lt_trans hord.1 hord.2) hord.2, unnormEdgeLen_apply]
  have hcanon : canonPair edges[ei].1 edges[ei].2 = edges[ei] := by
    rw [canonPair, min_eq_left hord.1.le, max_eq_right hord.1.le]
  rw [hcanon, List.Nodup.idxOf_getElem hv.2 ei hei]

theorem edgeSym2OfIdx_mem_edgeFinset {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (ei : ℕ) (hei : ei < edges.length) :
    edgeSym2OfIdx hv ei hei ∈ (indexedGraph k edges).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  dsimp only [edgeSym2OfIdx]
  rw [SimpleGraph.mem_edgeSet, indexedGraph_adj_iff]
  have hmem : edges[ei] ∈ edges := List.getElem_mem hei
  have h := hv.1 _ hmem
  refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, Or.inl hmem⟩

theorem edgeSym2OfIdx_injective {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {i j : ℕ} (hi : i < edges.length) (hj : j < edges.length)
    (heq : edgeSym2OfIdx hv i hi = edgeSym2OfIdx hv j hj) : i = j := by
  dsimp only [edgeSym2OfIdx] at heq
  have hi_lt := (hv.1 _ (List.getElem_mem hi)).1
  have hj_lt := (hv.1 _ (List.getElem_mem hj)).1
  have hpair : edges[i] = edges[j] := by
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
    · have c1 : edges[i].1 = edges[j].2 := congrArg Fin.val h1
      have c2 : edges[i].2 = edges[j].1 := congrArg Fin.val h2
      omega
  exact (List.Nodup.getElem_inj_iff hv.2).mp hpair

theorem unnormEdgeLen_totalLength {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL : L.length = edges.length) :
    (unnormEdgeLen k edges L).totalLength = (L.sum : ℝ) := by
  rw [EdgeLength.totalLength_eq_sum]
  let f : Fin edges.length → Sym2 (Fin k) := fun i => edgeSym2OfIdx hv i.1 i.2
  have hbij : (indexedGraph k edges).edgeFinset = Finset.univ.image f := by
    ext e
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        have hmem : canonPair u.1 v.1 ∈ edges := (canonPair_mem_iff hv u v).mpr he
        let idx := edges.idxOf (canonPair u.1 v.1)
        have hidx : idx < edges.length := List.idxOf_lt_length_of_mem hmem
        refine Finset.mem_image.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f, edgeSym2OfIdx]
        have hget : edges[idx] = canonPair u.1 v.1 := List.getElem_idxOf hidx
        have hord := hv.1 _ (List.getElem_mem hidx)
        rcases le_total u.1 v.1 with h | h
        · have h1 : edges[idx].1 = u.1 := by rw [hget, canonPair, min_eq_left h]
          have h2 : edges[idx].2 = v.1 := by rw [hget, canonPair, max_eq_right h]
          have hu' : (⟨edges[idx].1, lt_trans hord.1 hord.2⟩ : Fin k) = u := Fin.ext h1
          have hv' : (⟨edges[idx].2, hord.2⟩ : Fin k) = v := Fin.ext h2
          rw [hu', hv']
        · have h1 : edges[idx].1 = v.1 := by rw [hget, canonPair, min_eq_right h]
          have h2 : edges[idx].2 = u.1 := by rw [hget, canonPair, max_eq_left h]
          have hu' : (⟨edges[idx].1, lt_trans hord.1 hord.2⟩ : Fin k) = v := Fin.ext h1
          have hv' : (⟨edges[idx].2, hord.2⟩ : Fin k) = u := Fin.ext h2
          rw [hu', hv', Sym2.eq_swap]
    · intro he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact edgeSym2OfIdx_mem_edgeFinset hv i.1 i.2
  rw [hbij, Finset.sum_image (fun a _ b _ h => Fin.ext (edgeSym2OfIdx_injective hv a.2 b.2 h))]
  have hterm : ∀ i : Fin edges.length,
      (unnormEdgeLen k edges L).len (f i) = (L.getD i.1 0 : ℝ) := by
    intro i
    dsimp only [f, edgeSym2OfIdx]
    rw [unnormEdgeLen_apply]
    have hord := hv.1 _ (List.getElem_mem i.2)
    have hcanon : canonPair edges[i.1].1 edges[i.1].2 = edges[i.1] := by
      rw [canonPair, min_eq_left hord.1.le, max_eq_right hord.1.le]
    rw [hcanon, List.Nodup.idxOf_getElem hv.2 i.1 i.2]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsum : (∑ i : Fin edges.length, L.getD i.1 0) = L.sum := by
    rw [← List.sum_ofFn (f := fun i : Fin edges.length => L.getD i.1 0)]
    congr 1
    apply List.ext_getElem (by simp [hL])
    intro i hi _
    simp only [List.getElem_ofFn]
    exact List.getD_eq_getElem L 0 (by omega)
  exact_mod_cast hsum

/-- Normalized real edge-length function `ℓ(e) = L(e) / L.sum` on `indexedGraph k edges`. -/
noncomputable def normEdgeLen (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) :
    EdgeLength (indexedGraph k edges) where
  len e := (unnormEdgeLen k edges L).len e / (L.sum : ℝ)
  nonneg e := div_nonneg ((unnormEdgeLen k edges L).nonneg e) (Nat.cast_nonneg _)

theorem normEdgeLen_apply (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (e : Sym2 (Fin k)) :
    (normEdgeLen k edges L).len e = (unnormEdgeLen k edges L).len e / (L.sum : ℝ) := by
  unfold normEdgeLen; rfl

theorem normEdgeLen_totalLength {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL : L.length = edges.length) (hpos : 0 < L.sum) :
    (normEdgeLen k edges L).totalLength = 1 := by
  rw [EdgeLength.totalLength_eq_sum]
  simp_rw [normEdgeLen_apply]
  rw [← Finset.sum_div, ← EdgeLength.totalLength_eq_sum, unnormEdgeLen_totalLength hv hL]
  have hR : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hpos
  exact div_self hR.ne'

theorem weightedWalkLen_normEdgeLen (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ)
    {u v : Fin k} (p : (indexedGraph k edges).Walk u v) :
    weightedWalkLen (normEdgeLen k edges L) p =
      weightedWalkLen (unnormEdgeLen k edges L) p / (L.sum : ℝ) := by
  rw [weightedWalkLen_eq_sum, weightedWalkLen_eq_sum]
  induction p.edges with
  | nil => simp
  | cons e es ih => simp [normEdgeLen_apply, ih, add_div]

theorem weightedDistReal_normEdgeLen (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ)
    (hpos : 0 < L.sum) (u v : Fin k) :
    weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v =
      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v / (L.sum : ℝ) := by
  have hS : (0 : ℝ) < (L.sum : ℝ) := by exact_mod_cast hpos
  by_cases hreach : (indexedGraph k edges).Reachable u v
  · obtain ⟨p1, hp1⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
      (normEdgeLen k edges L) hreach
    obtain ⟨p2, hp2⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
      (unnormEdgeLen k edges L) hreach
    have hp1_real : weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v =
        weightedWalkLen (normEdgeLen k edges L) p1.1 := by
      rw [weightedDistReal_eq_toReal, ← hp1, ENNReal.toReal_ofReal (weightedWalkLen_nonneg _ _)]
    have hp2_real : weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v =
        weightedWalkLen (unnormEdgeLen k edges L) p2.1 := by
      rw [weightedDistReal_eq_toReal, ← hp2, ENNReal.toReal_ofReal (weightedWalkLen_nonneg _ _)]
    have hle1 : weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v ≤
        weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v / (L.sum : ℝ) := by
      rw [hp2_real, ← weightedWalkLen_normEdgeLen]
      exact weightedDistReal_le_of_walk (normEdgeLen k edges L) p2.1
    have hle2 :
        weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) u v / (L.sum : ℝ) ≤
          weightedDistReal (indexedGraph k edges) (normEdgeLen k edges L) u v := by
      rw [hp1_real, weightedWalkLen_normEdgeLen]
      exact div_le_div_of_nonneg_right
        (weightedDistReal_le_of_walk (unnormEdgeLen k edges L) p1.1) hS.le
    exact le_antisymm hle1 hle2
  · rw [weightedDistReal_eq_toReal, weightedDistReal_eq_toReal,
      weightedDist_eq_top_of_not_reachable _ hreach,
      weightedDist_eq_top_of_not_reachable _ hreach]
    simp

end IndexedGraph

/-! ### Integer Bellman–Ford shortest paths -/

section BellmanFordAlgo

/-- One entry of the Bellman–Ford DP table: `none` when unreached, or `some (dist, edgeIdxs)`
recording a valid walk of total integer weight `dist` using the edge indices in `edgeIdxs`. -/
abbrev BFEntry := Option (ℕ × List ℕ)

/-- Bellman–Ford DP table indexed by vertex `0, …, k - 1`. -/
abbrev BFTable := List BFEntry

/-- Pick the shorter of two optional `(distance, path)` candidates. -/
def optPathMin (a b : BFEntry) : BFEntry :=
  a.elim b fun x => b.elim (some x) fun y => if y.1 < x.1 then some y else some x

/-- Minimum `(distance, path)` across a list of candidates. -/
def bfMin (l : List BFEntry) : BFEntry :=
  l.foldl optPathMin none

/-- Relax all incident edges into vertex `v` given the current DP table `dp`. -/
def bfRelaxVertex (edges : List (ℕ × ℕ)) (L : List ℕ) (dp : BFTable) (v : ℕ) : BFEntry :=
  let cur := dp.getD v none
  let cands := (List.range edges.length).map fun ei =>
    let e := edges.getD ei (0, 0)
    let w := L.getD ei 0
    if decide (e.1 = v) then (dp.getD e.2 none).map (fun p => (p.1 + w, ei :: p.2))
    else if decide (e.2 = v) then (dp.getD e.1 none).map (fun p => (p.1 + w, ei :: p.2))
    else none
  optPathMin cur (bfMin cands)

/-- One synchronous Bellman–Ford relaxation round over all `k` vertices. -/
def bfStep (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (dp : BFTable) : BFTable :=
  (List.range k).map (bfRelaxVertex edges L dp)

/-- Initial Bellman–Ford table from source vertex `s`: `0` at `s`, `none` elsewhere. -/
def bfInit (k s : ℕ) : BFTable :=
  (List.range k).map fun v => if decide (v = s) then some (0, []) else none

/-- Full `k`-round Bellman–Ford shortest-path table from source `s`. -/
def bellmanFord (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (s : ℕ) : BFTable :=
  (bfStep k edges L)^[k] (bfInit k s)

/-- Single-source shortest-path distances (dropping the explicit edge lists). -/
def bfDist (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (s : ℕ) : List (Option ℕ) :=
  (bellmanFord k edges L s).map fun o => o.map Prod.fst

/-- All-pairs integer shortest-path distance matrix indexed by `s, v ∈ {0, …, k - 1}`. -/
def allPairsDist (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) : List (List (Option ℕ)) :=
  (List.range k).map (bfDist k edges L)

/-- Vertices in `{0, …, k - 1}` reachable from `s` in `indexedGraph k edges`. -/
def reachComponent (k : ℕ) (edges : List (ℕ × ℕ)) (s : ℕ) : List ℕ :=
  let dp := bellmanFord k edges (List.replicate edges.length 1) s
  (List.range k).filter fun v => (dp.getD v none).isSome

end BellmanFordAlgo

/-! ### Exactness of Bellman–Ford -/

section BellmanFordCorrectness

private lemma optPathMin_none_left (b : BFEntry) : optPathMin none b = b := rfl

private lemma optPathMin_none_right (a : BFEntry) : optPathMin a none = a := by
  cases a <;> rfl

private lemma optPathMin_some_some (x y : ℕ × List ℕ) :
    optPathMin (some x) (some y) = if y.1 < x.1 then some y else some x := rfl

private lemma optPathMin_mem (a b : BFEntry) :
    optPathMin a b = a ∨ optPathMin a b = b := by
  rcases a with _ | x
  · exact Or.inr rfl
  · rcases b with _ | y
    · exact Or.inl rfl
    · dsimp only [optPathMin, Option.elim]
      split_ifs <;> simp

private lemma optPathMin_le_left {a b : BFEntry} {x : ℕ × List ℕ} (ha : a = some x) :
    ∃ z, optPathMin a b = some z ∧ z.1 ≤ x.1 := by
  subst ha
  rcases b with _ | y
  · exact ⟨x, rfl, le_rfl⟩
  · dsimp only [optPathMin, Option.elim]
    split_ifs with h
    · exact ⟨y, rfl, h.le⟩
    · exact ⟨x, rfl, le_rfl⟩

private lemma optPathMin_le_right {a b : BFEntry} {y : ℕ × List ℕ} (hb : b = some y) :
    ∃ z, optPathMin a b = some z ∧ z.1 ≤ y.1 := by
  subst hb
  rcases a with _ | x
  · exact ⟨y, rfl, le_rfl⟩
  · dsimp only [optPathMin, Option.elim]
    split_ifs with h
    · exact ⟨y, rfl, le_rfl⟩
    · exact ⟨x, rfl, not_lt.mp h⟩

private lemma foldl_optPathMin_mem (l : List BFEntry) (acc : BFEntry) :
    l.foldl optPathMin acc = acc ∨ l.foldl optPathMin acc ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rw [List.foldl_cons]
    rcases ih (optPathMin acc a) with h | h
    · rw [h]
      rcases optPathMin_mem acc a with h' | h'
      · exact Or.inl h'
      · rw [h']; exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma bfMin_mem_of_some {l : List BFEntry} {z : ℕ × List ℕ} (h : bfMin l = some z) :
    some z ∈ l := by
  dsimp only [bfMin] at h
  rcases foldl_optPathMin_mem l none with h0 | hmem
  · rw [h0] at h; cases h
  · rwa [h] at hmem

private lemma foldl_optPathMin_le_acc (l : List BFEntry) {acc : BFEntry} {x : ℕ × List ℕ}
    (ha : acc = some x) :
    ∃ z, l.foldl optPathMin acc = some z ∧ z.1 ≤ x.1 := by
  induction l generalizing acc x with
  | nil => exact ⟨x, ha, le_rfl⟩
  | cons a t ih =>
    rw [List.foldl_cons]
    obtain ⟨w, hw, hwx⟩ := optPathMin_le_left (b := a) ha
    obtain ⟨z, hz, hzw⟩ := ih hw
    exact ⟨z, hz, hzw.trans hwx⟩

private lemma foldl_optPathMin_le_mem {l : List BFEntry} {y : ℕ × List ℕ} (hy : some y ∈ l)
    (acc : BFEntry) :
    ∃ z, l.foldl optPathMin acc = some z ∧ z.1 ≤ y.1 := by
  induction l generalizing acc with
  | nil => cases hy
  | cons a t ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hy with rfl | ht
    · obtain ⟨w, hw, hwy⟩ := optPathMin_le_right (a := acc) rfl
      obtain ⟨z, hz, hzw⟩ := foldl_optPathMin_le_acc t hw
      exact ⟨z, hz, hzw.trans hwy⟩
    · exact ih ht (optPathMin acc a)

private lemma bfMin_le_mem {l : List BFEntry} {y : ℕ × List ℕ} (hy : some y ∈ l) :
    ∃ z, bfMin l = some z ∧ z.1 ≤ y.1 :=
  foldl_optPathMin_le_mem hy none

/-- A list `ps` of edge indices represents a walk from `v` back to `s` in `indexedGraph k edges`
whose total integer weight under `L` equals `d`. -/
def ValidEdgePath {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s v : Fin k) (d : ℕ) (ps : List ℕ) : Prop :=
  ∃ hlt : ∀ ei ∈ ps, ei < edges.length,
    ∃ w : (indexedGraph k edges).Walk v s,
      w.edges = ps.attach.map (fun x => edgeSym2OfIdx hv x.1 (hlt x.1 x.2)) ∧
      weightedWalkLen (unnormEdgeLen k edges L) w = (d : ℝ)

theorem ValidEdgePath.hlt {k : ℕ} {edges : List (ℕ × ℕ)} {hv : EdgesValid k edges}
    {L : List ℕ} {s v : Fin k} {d : ℕ} {ps : List ℕ}
    (h : ValidEdgePath hv L s v d ps) : ∀ ei ∈ ps, ei < edges.length :=
  h.1

theorem ValidEdgePath.exists_walk {k : ℕ} {edges : List (ℕ × ℕ)} {hv : EdgesValid k edges}
    {L : List ℕ} {s v : Fin k} {d : ℕ} {ps : List ℕ}
    (h : ValidEdgePath hv L s v d ps) :
    ∃ w : (indexedGraph k edges).Walk v s,
      w.edges = ps.attach.map (fun x => edgeSym2OfIdx hv x.1 (h.hlt x.1 x.2)) ∧
      weightedWalkLen (unnormEdgeLen k edges L) w = (d : ℝ) :=
  h.2

private lemma validEdgePath_nil {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s : Fin k) :
    ValidEdgePath hv L s s 0 [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), .nil, rfl, by simp [weightedWalkLen_eq_sum]⟩

private lemma validEdgePath_cons {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) {s u v : Fin k} {d : ℕ} {ps : List ℕ}
    (hp : ValidEdgePath hv L s u d ps) {ei : ℕ} (hei : ei < edges.length)
    (hend : (edges[ei].1 = v.1 ∧ edges[ei].2 = u.1) ∨ (edges[ei].2 = v.1 ∧ edges[ei].1 = u.1)) :
    ValidEdgePath hv L s v (d + L.getD ei 0) (ei :: ps) := by
  obtain ⟨hlt, w, hw_edges, hw_len⟩ := hp
  have hlt' : ∀ j ∈ ei :: ps, j < edges.length := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hei
    · exact hlt j hj'
  have hmem_e : edges[ei] ∈ edges := List.getElem_mem hei
  have hord := hv.1 _ hmem_e
  have hadj : (indexedGraph k edges).Adj v u := by
    rw [indexedGraph_adj_iff]
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ?_⟩
      simp [← h1, ← h2, hmem_e]
    · refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr ?_⟩
      simp [← h1, ← h2, hmem_e]
  have hsym : s(v, u) = edgeSym2OfIdx hv ei hei := by
    dsimp only [edgeSym2OfIdx]
    rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv1 : v = ⟨edges[ei].1, lt_trans hord.1 hord.2⟩ := Fin.ext h1.symm
      have hu1 : u = ⟨edges[ei].2, hord.2⟩ := Fin.ext h2.symm
      rw [hv1, hu1]
    · have hv1 : v = ⟨edges[ei].2, hord.2⟩ := Fin.ext h1.symm
      have hu1 : u = ⟨edges[ei].1, lt_trans hord.1 hord.2⟩ := Fin.ext h2.symm
      rw [hv1, hu1, Sym2.eq_swap]
  refine ⟨hlt', SimpleGraph.Walk.cons hadj w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.edges_cons, hsym, hw_edges]
    simp only [List.attach_cons, List.map_cons, List.map_map]
    rfl
  · rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      ← weightedWalkLen_eq_sum, hw_len, hsym]
    have hget : edges.getD ei (0, 0) = edges[ei] := List.getD_eq_getElem edges (0, 0) hei
    have hlen_e : (unnormEdgeLen k edges L).len (edgeSym2OfIdx hv ei hei) = (L.getD ei 0 : ℝ) := by
      dsimp only [edgeSym2OfIdx]
      have h1 := unnormEdgeLen_at_idx hv L hei
        (by rw [hget]; exact lt_trans hord.1 hord.2) (by rw [hget]; exact hord.2)
      simpa only [hget] using h1
    rw [hlen_e, Nat.cast_add, add_comm]

private lemma bfStep_length (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (dp : BFTable) :
    (bfStep k edges L dp).length = k := by
  simp [bfStep]

private lemma bfInit_length (k s : ℕ) : (bfInit k s).length = k := by
  simp [bfInit]

private lemma bf_iter_length (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (s t : ℕ) :
    ((bfStep k edges L)^[t] (bfInit k s)).length = k := by
  cases t with
  | zero => exact bfInit_length k s
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact bfStep_length k edges L _

private lemma bf_sound_step {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s : Fin k) {t : ℕ} {dp : BFTable}
    (hdp : ∀ v : Fin k, ∀ d ps, dp.getD v.1 none = some (d, ps) →
      ps.length ≤ t ∧ ValidEdgePath hv L s v d ps) :
    ∀ v : Fin k, ∀ d ps, (bfStep k edges L dp).getD v.1 none = some (d, ps) →
      ps.length ≤ t + 1 ∧ ValidEdgePath hv L s v d ps := by
  intro v d ps hv_eq
  have hget : (bfStep k edges L dp).getD v.1 none = bfRelaxVertex edges L dp v.1 := by
    rw [bfStep, List.getD_eq_getElem _ _ (by simp [v.2]), List.getElem_map, List.getElem_range]
  rw [hget, bfRelaxVertex] at hv_eq
  rcases optPathMin_mem (dp.getD v.1 none) _ with hcur | hcand
  · rw [hcur] at hv_eq
    have ⟨hlen, hval⟩ := hdp v d ps hv_eq
    exact ⟨Nat.le_succ_of_le hlen, hval⟩
  · rw [hcand] at hv_eq
    have hmem := bfMin_mem_of_some hv_eq
    rcases List.mem_map.mp hmem with ⟨ei, hei_r, hei_eq⟩
    have hei : ei < edges.length := List.mem_range.mp hei_r
    have he_get : edges.getD ei (0, 0) = edges[ei] := List.getD_eq_getElem edges (0, 0) hei
    have hord := hv.1 _ (List.getElem_mem hei)
    dsimp only at hei_eq
    rw [he_get] at hei_eq
    split_ifs at hei_eq with h1 h2
    · have h1' : edges[ei].1 = v.1 := of_decide_eq_true h1
      rcases hopt : dp.getD edges[ei].2 none with _ | ⟨du, pu⟩
      · rw [hopt] at hei_eq; cases hei_eq
      · rw [hopt] at hei_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hei_eq
        obtain ⟨rfl, rfl⟩ := hei_eq
        let u : Fin k := ⟨edges[ei].2, hord.2⟩
        have ⟨hlen, hval⟩ := hdp u du pu hopt
        refine ⟨by simp; omega, validEdgePath_cons hv L hval hei (Or.inl ⟨h1', rfl⟩)⟩
    · have h2' : edges[ei].2 = v.1 := of_decide_eq_true h2
      rcases hopt : dp.getD edges[ei].1 none with _ | ⟨du, pu⟩
      · rw [hopt] at hei_eq; cases hei_eq
      · rw [hopt] at hei_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hei_eq
        obtain ⟨rfl, rfl⟩ := hei_eq
        let u : Fin k := ⟨edges[ei].1, lt_trans hord.1 hord.2⟩
        have ⟨hlen, hval⟩ := hdp u du pu hopt
        refine ⟨by simp; omega, validEdgePath_cons hv L hval hei (Or.inr ⟨h2', rfl⟩)⟩

private lemma bf_sound_iter {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s : Fin k) (t : ℕ) :
    ∀ v : Fin k, ∀ d ps, ((bfStep k edges L)^[t] (bfInit k s)).getD v.1 none = some (d, ps) →
      ps.length ≤ t ∧ ValidEdgePath hv L s v d ps := by
  induction t with
  | zero =>
    intro v d ps hv_eq
    have hget : (bfInit k s.1).getD v.1 none =
        if decide (v.1 = s.1) then some (0, []) else none := by
      rw [bfInit, List.getD_eq_getElem _ _ (by simp [v.2]), List.getElem_map, List.getElem_range]
    rw [Function.iterate_zero_apply, hget] at hv_eq
    split_ifs at hv_eq with hvs
    · have hvs' : v = s := Fin.ext (of_decide_eq_true hvs)
      subst hvs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hv_eq
      obtain ⟨rfl, rfl⟩ := hv_eq
      exact ⟨le_rfl, validEdgePath_nil hv L v⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact bf_sound_step hv L s ih

private lemma bf_optimal_iter {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s : Fin k) :
    ∀ (t : ℕ) (v : Fin k) (w : (indexedGraph k edges).Walk v s),
      w.length ≤ t →
      ∃ d ps, ((bfStep k edges L)^[t] (bfInit k s)).getD v.1 none = some (d, ps) ∧
        (d : ℝ) ≤ weightedWalkLen (unnormEdgeLen k edges L) w := by
  intro t
  induction t with
  | zero =>
    intro v w hw
    cases w with
    | nil =>
      refine ⟨0, [], ?_, by simp [weightedWalkLen_eq_sum]⟩
      rw [Function.iterate_zero_apply, bfInit, List.getD_eq_getElem _ _ (by simp [s.2]),
        List.getElem_map, List.getElem_range]
      simp
    | cons _ _ => simp at hw
  | succ t ih =>
    intro v w hw
    rw [Function.iterate_succ_apply']
    have hget : (bfStep k edges L ((bfStep k edges L)^[t] (bfInit k s))).getD v.1 none =
        bfRelaxVertex edges L ((bfStep k edges L)^[t] (bfInit k s)) v.1 := by
      rw [bfStep, List.getD_eq_getElem _ _ (by simp [v.2]), List.getElem_map, List.getElem_range]
    rw [hget, bfRelaxVertex]
    cases w with
    | nil =>
      obtain ⟨d, ps, hdp, hd⟩ := ih s .nil (Nat.zero_le t)
      obtain ⟨z, hz, hzd⟩ := optPathMin_le_left (b := _) hdp
      exact ⟨z.1, z.2, hz, le_trans (by exact_mod_cast hzd) hd⟩
    | @cons _ u _ hadj rest =>
      have hrest : rest.length ≤ t := by simp only [SimpleGraph.Walk.length_cons] at hw; omega
      obtain ⟨du, pu, hdp_u, hdu⟩ := ih u rest hrest
      have hmem : canonPair v.1 u.1 ∈ edges := (canonPair_mem_iff hv v u).mpr hadj
      let ei := edges.idxOf (canonPair v.1 u.1)
      have hei : ei < edges.length := List.idxOf_lt_length_of_mem hmem
      have hget_e : edges.getD ei (0, 0) = canonPair v.1 u.1 := by
        rw [List.getD_eq_getElem edges (0, 0) hei, List.getElem_idxOf hei]
      have hne_vu : v.1 ≠ u.1 := fun h => hadj.ne (Fin.ext h)
      have hcand_mem : some (du + L.getD ei 0, ei :: pu) ∈
          (List.range edges.length).map (fun j =>
            let e := edges.getD j (0, 0)
            let w := L.getD j 0
            if decide (e.1 = v.1) then
              (((bfStep k edges L)^[t] (bfInit k s)).getD e.2 none).map fun p => (p.1 + w, j :: p.2)
            else if decide (e.2 = v.1) then
              (((bfStep k edges L)^[t] (bfInit k s)).getD e.1 none).map fun p => (p.1 + w, j :: p.2)
            else none) := by
        refine List.mem_map.mpr ⟨ei, List.mem_range.mpr hei, ?_⟩
        dsimp only
        rw [hget_e, canonPair]
        rcases lt_or_gt_of_ne hne_vu with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          simp only [decide_true, ↓reduceIte, hdp_u, Option.map_some]
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]
          have hne' : ¬(u.1 = v.1) := hne_vu.symm
          simp only [hne', decide_false, Bool.false_eq_true, ↓reduceIte, decide_true, hdp_u,
            Option.map_some]
      obtain ⟨y, hy_eq, hy_le⟩ := bfMin_le_mem hcand_mem
      obtain ⟨z, hz_eq, hz_le⟩ := optPathMin_le_right (a := _) hy_eq
      refine ⟨z.1, z.2, hz_eq, ?_⟩
      have hstep_len : (unnormEdgeLen k edges L).len s(v, u) = (L.getD ei 0 : ℝ) := by
        rw [unnormEdgeLen_apply]
      rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
        ← weightedWalkLen_eq_sum, hstep_len]
      have hle_nat : z.1 ≤ du + L.getD ei 0 := hz_le.trans hy_le
      have hle_real : (z.1 : ℝ) ≤ (du : ℝ) + (L.getD ei 0 : ℝ) := by exact_mod_cast hle_nat
      linarith

/-- **Exact specification of `bellmanFord`**: on a valid indexed graph `(k, edges)`, entry `v` of
`bellmanFord k edges L s` is `some (d, ps)` iff `s` reaches `v`, in which case `(d : ℝ)` equals
`weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v`, `ps` corresponds to a
walk from `s` to `v` of length `d` (`w.edges = ps.reverse.map ...`), and whenever every entry of
`L` is strictly positive, `ps` has no duplicate edge indices (`ps.Nodup`). -/
theorem bellmanFord_spec {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s v : Fin k) :
    ((bellmanFord k edges L s.1).getD v.1 none).isSome = true ↔
      (indexedGraph k edges).Reachable s v := by
  constructor
  · intro hsome
    obtain ⟨⟨d, ps⟩, hget⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_, _, w, _, _⟩ := bf_sound_iter hv L s k v d ps hget
    exact w.reachable.symm
  · intro hreach
    obtain ⟨p, _⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
      (unnormEdgeLen k edges L) hreach
    have hlen : p.1.reverse.length ≤ k := by
      rw [SimpleGraph.Walk.length_reverse]
      have hlt : p.1.length < Fintype.card (Fin k) := p.2.length_lt
      rw [Fintype.card_fin] at hlt
      omega
    obtain ⟨d, ps, hget, _⟩ := bf_optimal_iter hv L s k v p.1.reverse hlen
    rw [bellmanFord, hget]; rfl

theorem bellmanFord_dist_eq {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) {s v : Fin k} {d : ℕ} {ps : List ℕ}
    (hget : (bellmanFord k edges L s.1).getD v.1 none = some (d, ps)) :
    (d : ℝ) = weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v ∧
    ps.length ≤ k ∧ ValidEdgePath hv L s v d ps := by
  obtain ⟨hlen_ps, hval⟩ := bf_sound_iter hv L s k v d ps hget
  obtain ⟨hlt, w, hw_edges, hw_len⟩ := hval
  have hreach : (indexedGraph k edges).Reachable s v := w.reachable.symm
  have hge : weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v ≤ (d : ℝ) := by
    have hrev : weightedWalkLen (unnormEdgeLen k edges L) w.reverse = (d : ℝ) := by
      rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_reverse, List.map_reverse,
        List.sum_reverse, ← weightedWalkLen_eq_sum, hw_len]
    rw [← hrev]
    exact weightedDistReal_le_of_walk (unnormEdgeLen k edges L) w.reverse
  obtain ⟨p, hp⟩ := weightedDist_achieved_by_path (indexedGraph k edges)
    (unnormEdgeLen k edges L) hreach
  have hp_dist : weightedWalkLen (unnormEdgeLen k edges L) p.1 =
      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v := by
    rw [weightedDistReal_eq_toReal, ← hp, ENNReal.toReal_ofReal (weightedWalkLen_nonneg _ _)]
  have hp_len : p.1.reverse.length ≤ k := by
    rw [SimpleGraph.Walk.length_reverse]
    have hlt' : p.1.length < Fintype.card (Fin k) := p.2.length_lt
    rw [Fintype.card_fin] at hlt'
    omega
  obtain ⟨d', ps', hget', hd'⟩ := bf_optimal_iter hv L s k v p.1.reverse hp_len
  rw [bellmanFord] at hget
  rw [hget] at hget'
  simp only [Option.some.injEq, Prod.mk.injEq] at hget'
  obtain ⟨rfl, rfl⟩ := hget'
  have hp_rev : weightedWalkLen (unnormEdgeLen k edges L) p.1.reverse =
      weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v := by
    rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_reverse, List.map_reverse,
      List.sum_reverse, ← weightedWalkLen_eq_sum, hp_dist]
  rw [hp_rev] at hd'
  exact ⟨le_antisymm hd' hge, hlen_ps, ⟨hlt, w, hw_edges, hw_len⟩⟩

private lemma walk_bypass_edges_sublist {k : ℕ} {edges : List (ℕ × ℕ)}
    {u v : Fin k} (w : (indexedGraph k edges).Walk u v) :
    w.bypass.edges.Sublist w.edges := by
  induction w with
  | nil => exact List.Sublist.refl _
  | @cons a b c h q ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with ha
    · have hdrop : (q.bypass.dropUntil a ha).edges.Sublist q.bypass.edges := by
        have heq := congrArg SimpleGraph.Walk.edges (SimpleGraph.Walk.take_spec q.bypass ha)
        rw [SimpleGraph.Walk.edges_append] at heq
        rw [← heq]
        exact List.sublist_append_right _ _
      exact hdrop.trans (ih.trans (List.sublist_cons_self _ _))
    · exact List.Sublist.cons_cons _ ih

private lemma weightedWalkLen_bypass_lt {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL : L.length = edges.length) (hL_pos : ∀ w ∈ L, 0 < w)
    {u v : Fin k} (w : (indexedGraph k edges).Walk u v) (hnot : ¬w.IsPath) :
    weightedWalkLen (unnormEdgeLen k edges L) w.bypass <
      weightedWalkLen (unnormEdgeLen k edges L) w := by
  have hsub : w.bypass.edges.Sublist w.edges := walk_bypass_edges_sublist w
  have hlen_lt : w.bypass.edges.length < w.edges.length := by
    rw [SimpleGraph.Walk.length_edges, SimpleGraph.Walk.length_edges]
    have hle := SimpleGraph.Walk.length_bypass_le_length w
    refine lt_of_le_of_ne hle fun heq => hnot ?_
    have hEq := (SimpleGraph.Walk.length_le_bypass_length_iff w).mp heq.ge
    rw [← hEq]
    exact w.bypass_isPath
  have hpos_e : ∀ e ∈ w.edges, 0 < (unnormEdgeLen k edges L).len e := by
    intro e he
    have he_set : e ∈ (indexedGraph k edges).edgeSet := w.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he_set
      have hmem : canonPair a.1 b.1 ∈ edges := (canonPair_mem_iff hv a b).mpr he_set
      have hidx : edges.idxOf (canonPair a.1 b.1) < edges.length :=
        List.idxOf_lt_length_of_mem hmem
      rw [unnormEdgeLen_apply, List.getD_eq_getElem L 0 (by omega)]
      exact_mod_cast hL_pos _ (List.getElem_mem (by omega))
  rw [weightedWalkLen_eq_sum, weightedWalkLen_eq_sum]
  clear hnot
  generalize w.bypass.edges = l₁, w.edges = l₂ at hsub hlen_lt hpos_e
  induction hsub with
  | slnil => simp at hlen_lt
  | @cons l₁ l₂ a h ih =>
    simp only [List.map_cons, List.sum_cons]
    have hlt_a : 0 < (unnormEdgeLen k edges L).len a := hpos_e a (List.mem_cons_self ..)
    have hle_tail : (l₁.map (unnormEdgeLen k edges L).len).sum ≤
        (l₂.map (unnormEdgeLen k edges L).len).sum := by
      clear ih hlt_a hlen_lt hpos_e
      induction h with
      | slnil => exact le_rfl
      | cons b _ ih' =>
        simp only [List.map_cons, List.sum_cons]
        linarith [(unnormEdgeLen k edges L).nonneg b]
      | cons_cons _ _ ih' =>
        simp only [List.map_cons, List.sum_cons]
        linarith
    linarith
  | @cons_cons l₁ l₂ a h ih =>
    simp only [List.map_cons, List.sum_cons]
    have hlen' : l₁.length < l₂.length := by simp only [List.length_cons] at hlen_lt; omega
    have hpos' : ∀ e ∈ l₂, 0 < (unnormEdgeLen k edges L).len e :=
      fun e he => hpos_e e (List.mem_cons_of_mem _ he)
    linarith [ih hlen' hpos']

/-- When every edge weight in `L` is strictly positive, the shortest-path edge-index list returned
by `bellmanFord` has no duplicate edge indices. -/
theorem bellmanFord_path_nodup {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    {L : List ℕ} (hL : L.length = edges.length) (hL_pos : ∀ w ∈ L, 0 < w)
    {s v : Fin k} {d : ℕ} {ps : List ℕ}
    (hget : (bellmanFord k edges L s.1).getD v.1 none = some (d, ps)) :
    ps.Nodup := by
  obtain ⟨hd_eq, _, hlt, w, hw_edges, hw_len⟩ := bellmanFord_dist_eq hv L hget
  have hpath : w.IsPath := by
    by_contra hnot
    have hlt_by := weightedWalkLen_bypass_lt hv hL hL_pos w hnot
    have hge_by : (d : ℝ) ≤ weightedWalkLen (unnormEdgeLen k edges L) w.bypass := by
      rw [hd_eq]
      have hrev : weightedWalkLen (unnormEdgeLen k edges L) w.bypass.reverse =
          weightedWalkLen (unnormEdgeLen k edges L) w.bypass := by
        rw [weightedWalkLen_eq_sum, SimpleGraph.Walk.edges_reverse, List.map_reverse,
          List.sum_reverse, ← weightedWalkLen_eq_sum]
      rw [← hrev]
      exact weightedDistReal_le_of_walk (unnormEdgeLen k edges L) w.bypass.reverse
    linarith
  have hnodup_e : w.edges.Nodup := hpath.edges_nodup
  rw [hw_edges] at hnodup_e
  have hnodup_att : ps.attach.Nodup := List.Nodup.of_map _ hnodup_e
  exact List.nodup_attach.mp hnodup_att

theorem allPairsDist_getD {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) (s v : Fin k) :
    (((allPairsDist k edges L).getD s.1 []).getD v.1 none).isSome = true ↔
      (indexedGraph k edges).Reachable s v := by
  have h1 : (allPairsDist k edges L).getD s.1 [] = bfDist k edges L s.1 := by
    rw [allPairsDist, List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map,
      List.getElem_range]
  rw [h1, bfDist]
  have hlen : (bellmanFord k edges L s.1).length = k := bf_iter_length k edges L s.1 k
  have h2 : ((bellmanFord k edges L s.1).map fun o => o.map Prod.fst).getD v.1 none =
      ((bellmanFord k edges L s.1).getD v.1 none).map Prod.fst := by
    rw [List.getD_eq_getElem _ _ (by simp [hlen, v.2]), List.getElem_map,
      List.getD_eq_getElem _ _ (by omega)]
  rw [h2, Option.isSome_map]
  exact bellmanFord_spec hv L s v

theorem allPairsDist_eq_some {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (L : List ℕ) {s v : Fin k} {d : ℕ}
    (h : ((allPairsDist k edges L).getD s.1 []).getD v.1 none = some d) :
    (d : ℝ) = weightedDistReal (indexedGraph k edges) (unnormEdgeLen k edges L) s v := by
  have h1 : (allPairsDist k edges L).getD s.1 [] = bfDist k edges L s.1 := by
    rw [allPairsDist, List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map,
      List.getElem_range]
  rw [h1, bfDist] at h
  have hlen : (bellmanFord k edges L s.1).length = k := bf_iter_length k edges L s.1 k
  rw [List.getD_eq_getElem _ _ (by simp [hlen, v.2]), List.getElem_map] at h
  rcases hbf : (bellmanFord k edges L s.1)[v.1]'(by omega) with _ | ⟨d', ps⟩
  · rw [hbf] at h; cases h
  · rw [hbf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hbf' : (bellmanFord k edges L s.1).getD v.1 none = some (d', ps) := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hbf
    exact (bellmanFord_dist_eq hv L hbf').1

theorem mem_reachComponent_iff {k : ℕ} {edges : List (ℕ × ℕ)} (hv : EdgesValid k edges)
    (s v : Fin k) :
    v.1 ∈ reachComponent k edges s.1 ↔ (indexedGraph k edges).Reachable s v := by
  simp only [reachComponent, List.mem_filter, List.mem_range, v.2, true_and]
  exact bellmanFord_spec hv (List.replicate edges.length 1) s v

end BellmanFordCorrectness

/-! ### Polynomial-time computability of Bellman–Ford, all-pairs distances, and reachability -/

section BellmanFordPolyTime

/-- Unary encoding of an indexed undirected edge `(u, v)`. -/
abbrev encIdxEdge : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary

/-- Encoding of a single Bellman–Ford DP entry `Option (ℕ × List ℕ)`. -/
abbrev encBFEntry : BFEntry ↪ List Bool :=
  encOption (encPair encNat (encList encUnary))

/-- Encoding of a Bellman–Ford DP table. -/
abbrev encBFTable : BFTable ↪ List Bool := encList encBFEntry

/-- Encoding of the Bellman–Ford parameter tuple `((k, edges), L)`. -/
abbrev encBFPar : (ℕ × List (ℕ × ℕ)) × List ℕ ↪ List Bool :=
  encPair (encPair encUnary (encList encIdxEdge)) (encList encNat)

/-- Encoding of the Bellman–Ford input `(((k, edges), L), s)`. -/
abbrev encBFIn : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ ↪ List Bool :=
  encPair encBFPar encUnary

private lemma length_encBFEntry_optPathMin (a b : BFEntry) :
    (encBFEntry (optPathMin a b)).length ≤
      max (encBFEntry a).length (encBFEntry b).length := by
  rcases optPathMin_mem a b with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

private lemma computableInPolyTime_optPathMin :
    ComputableInPolyTime (fun p : BFEntry × BFEntry => optPathMin p.1 p.2)
      (encPair encBFEntry encBFEntry) encBFEntry := by
  dsimp only [optPathMin, encBFEntry]
  fun_prop

private lemma computableInPolyTime_bfMin :
    ComputableInPolyTime bfMin (encList encBFEntry) encBFEntry := by
  have h := ComputableInPolyTime.foldl' (encA := encBFEntry) (encL := encList encBFEntry)
    (encB := encBFEntry) (list := id) (init := fun _ => none) (step := optPathMin)
    ComputableInPolyTime.id' (ComputableInPolyTime.const none) computableInPolyTime_optPathMin
    (B := fun l => (encList encBFEntry l).length) .self (fun l i _ => by
      dsimp only [id_eq]
      rcases foldl_optPathMin_mem (l.take i) none with h0 | hmem
      · rw [h0]; simp [encBFEntry]
      · exact SizedListEncoding.length_elem_le (encA := encBFEntry) (encL := encList encBFEntry)
          l _ (List.mem_of_mem_take hmem))
  exact h

private lemma computableInPolyTime_bfStep :
    ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × List ℕ) × BFTable => bfStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair encBFPar encBFTable) encBFTable := by
  have hrelax : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × List ℕ) × BFTable) × ℕ =>
        bfRelaxVertex q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encBFPar encBFTable) encUnary) encBFEntry := by
    have hcands : ComputableInPolyTime
        (fun q : (((ℕ × List (ℕ × ℕ)) × List ℕ) × BFTable) × ℕ =>
          (List.range q.1.1.1.2.length).map fun ei =>
            let e := q.1.1.1.2.getD ei (0, 0)
            let w := q.1.1.2.getD ei 0
            if decide (e.1 = q.2) then
              (q.1.2.getD e.2 none).map (fun p => (p.1 + w, ei :: p.2))
            else if decide (e.2 = q.2) then
              (q.1.2.getD e.1 none).map (fun p => (p.1 + w, ei :: p.2))
            else none)
        (encPair (encPair encBFPar encBFTable) encUnary) (encList encBFEntry) := by
      dsimp only [encBFPar, encBFTable, encBFEntry, encIdxEdge]
      fun_prop
    have hmin : ComputableInPolyTime
        (fun q : (((ℕ × List (ℕ × ℕ)) × List ℕ) × BFTable) × ℕ =>
          bfMin ((List.range q.1.1.1.2.length).map fun ei =>
            let e := q.1.1.1.2.getD ei (0, 0)
            let w := q.1.1.2.getD ei 0
            if decide (e.1 = q.2) then
              (q.1.2.getD e.2 none).map (fun p => (p.1 + w, ei :: p.2))
            else if decide (e.2 = q.2) then
              (q.1.2.getD e.1 none).map (fun p => (p.1 + w, ei :: p.2))
            else none))
        (encPair (encPair encBFPar encBFTable) encUnary) encBFEntry :=
      computableInPolyTime_bfMin.comp hcands
    have hcur : ComputableInPolyTime
        (fun q : (((ℕ × List (ℕ × ℕ)) × List ℕ) × BFTable) × ℕ => q.1.2.getD q.2 none)
        (encPair (encPair encBFPar encBFTable) encUnary) encBFEntry := by
      dsimp only [encBFPar, encBFTable, encBFEntry, encIdxEdge]
      fun_prop
    exact computableInPolyTime_optPathMin.comp (hcur.prod hmin)
  dsimp only [bfStep]
  exact ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBFEntry)
    (by dsimp only [encBFPar, encBFTable, encBFEntry, encIdxEdge]; fun_prop) hrelax

private lemma computableInPolyTime_bfInit :
    ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bfInit x.1.1.1 x.2)
      encBFIn encBFTable := by
  dsimp only [bfInit, encBFIn, encBFPar, encBFTable, encBFEntry, encIdxEdge]
  fun_prop

/-- Size invariant of the Bellman–Ford DP table after `t` rounds: length `k`, every distance
bounded by `t * L.sum`, and every path of length `≤ t` with edge indices `< edges.length`. -/
private def BFSize (k m maxW t : ℕ) (dp : BFTable) : Prop :=
  dp.length = k ∧
    ∀ o ∈ dp, ∀ d ps, o = some (d, ps) →
      d ≤ t * maxW ∧ ps.length ≤ t ∧ ∀ ei ∈ ps, ei < m

private lemma bfSize_init (k m maxW s : ℕ) : BFSize k m maxW 0 (bfInit k s) := by
  refine ⟨bfInit_length k s, fun o ho d ps heq => ?_⟩
  rcases List.mem_map.mp ho with ⟨v, _, rfl⟩
  split_ifs at heq
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp

private lemma bfSize_getD {k m maxW t : ℕ} {dp : BFTable} (h : BFSize k m maxW t dp)
    (u d : ℕ) (ps : List ℕ) (heq : dp.getD u none = some (d, ps)) :
    d ≤ t * maxW ∧ ps.length ≤ t ∧ ∀ ei ∈ ps, ei < m := by
  rw [List.getD_eq_getElem?_getD] at heq
  rcases hu : dp[u]? with _ | o
  · rw [hu] at heq; cases heq
  · rw [hu] at heq
    exact h.2 o (List.mem_of_getElem? hu) d ps heq

private lemma bfSize_step {k : ℕ} {edges : List (ℕ × ℕ)} {L : List ℕ} {t : ℕ} {dp : BFTable}
    (h : BFSize k edges.length L.sum t dp) :
    BFSize k edges.length L.sum (t + 1) (bfStep k edges L dp) := by
  refine ⟨bfStep_length k edges L dp, fun o ho d ps heq => ?_⟩
  rcases List.mem_map.mp ho with ⟨v, _, rfl⟩
  dsimp only [bfRelaxVertex] at heq
  rcases optPathMin_mem (dp.getD v none) _ with hcur | hcand
  · rw [hcur] at heq
    obtain ⟨hd, hlen, hmem⟩ := bfSize_getD h v d ps heq
    exact ⟨hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)), Nat.le_succ_of_le hlen, hmem⟩
  · rw [hcand] at heq
    have hmem := bfMin_mem_of_some heq
    rcases List.mem_map.mp hmem with ⟨ei, hei_r, hei_eq⟩
    have hei : ei < edges.length := List.mem_range.mp hei_r
    have hw_le : L.getD ei 0 ≤ L.sum := by
      by_cases hlt : ei < L.length
      · rw [List.getD_eq_getElem L 0 hlt]
        exact List.le_sum_of_mem (List.getElem_mem hlt)
      · rw [List.getD_eq_default L 0 (not_lt.mp hlt)]; exact Nat.zero_le _
    split_ifs at hei_eq with h1 h2
    · rcases hopt : dp.getD (edges.getD ei (0, 0)).2 none with _ | ⟨du, pu⟩
      · rw [hopt] at hei_eq; cases hei_eq
      · rw [hopt] at hei_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hei_eq
        obtain ⟨rfl, rfl⟩ := hei_eq
        obtain ⟨hdu, hlenu, hmemu⟩ := bfSize_getD h _ du pu hopt
        refine ⟨by rw [Nat.succ_mul]; omega, by simp; omega, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hei
        · exact hmemu j hj'
    · rcases hopt : dp.getD (edges.getD ei (0, 0)).1 none with _ | ⟨du, pu⟩
      · rw [hopt] at hei_eq; cases hei_eq
      · rw [hopt] at hei_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hei_eq
        obtain ⟨rfl, rfl⟩ := hei_eq
        obtain ⟨hdu, hlenu, hmemu⟩ := bfSize_getD h _ du pu hopt
        refine ⟨by rw [Nat.succ_mul]; omega, by simp; omega, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hei
        · exact hmemu j hj'

private lemma bfSize_iter (k : ℕ) (edges : List (ℕ × ℕ)) (L : List ℕ) (s t : ℕ) :
    BFSize k edges.length L.sum t ((bfStep k edges L)^[t] (bfInit k s)) := by
  induction t with
  | zero => exact bfSize_init k edges.length L.sum s
  | succ t ih => rw [Function.iterate_succ_apply']; exact bfSize_step ih

private lemma length_encNat_sum_le (L : List ℕ) :
    (encNat L.sum).length ≤ (encList encNat L).length + L.length := by
  rw [length_encNat_eq_size]
  have h1 : ∀ n ∈ L, n.size ≤ (encList encNat L).length := fun n hn => by
    rw [← length_encNat_eq_size]
    exact SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) L n hn
  have h2 := Nat.size_sum_le h1
  have h3 : L.length.size ≤ L.length := by
    rw [← length_encNat_eq_size]; exact length_encNat_le_self L.length
  omega

private lemma length_encBFTable_le {k m t : ℕ} {L : List ℕ} {dp : BFTable}
    (h : BFSize k m L.sum t dp) (ht : t ≤ k) :
    (encBFTable dp).length ≤
      k * (2 * (1 + 2 * (k + (encList encNat L).length + L.length) + 1 +
        k * (2 * m + 1)) + 1) := by
  have hbound : ∀ o ∈ dp, (encBFEntry o).length ≤
      1 + 2 * (k + (encList encNat L).length + L.length) + 1 + k * (2 * m + 1) := by
    intro o ho
    rcases o with _ | ⟨d, ps⟩
    · simp [encBFEntry]
    · obtain ⟨hd, hlen_ps, hmem_ps⟩ := h.2 _ ho d ps rfl
      have hd_le : d ≤ k * L.sum := hd.trans (Nat.mul_le_mul_right _ ht)
      have hd_enc : (encNat d).length ≤ k + (encList encNat L).length + L.length := by
        calc (encNat d).length ≤ (encNat (k * L.sum)).length := length_encNat_mono hd_le
          _ ≤ (encNat k).length + (encNat L.sum).length := length_encNat_mul_le k L.sum
          _ ≤ k + ((encList encNat L).length + L.length) :=
            Nat.add_le_add (length_encNat_le_self k) (length_encNat_sum_le L)
          _ = k + (encList encNat L).length + L.length := by omega
      have hps_enc : (encList encUnary ps).length ≤ k * (2 * m + 1) := by
        have h1 := length_encList_le encUnary ps (b := m) fun ei hei => by
          simp only [encUnary_apply, List.length_replicate]; exact (hmem_ps ei hei).le
        exact h1.trans (Nat.mul_le_mul_right _ (hlen_ps.trans ht))
      simp only [encBFEntry, encOption_some, List.length_cons, length_encPair]
      omega
  have := length_encList_le encBFEntry dp hbound
  rwa [h.1] at this

private lemma le_encBFIn (x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ) :
    x.1.1.1 ≤ (encBFIn x).length ∧
    x.1.1.2.length ≤ (encBFIn x).length ∧
    (encList encNat x.1.2).length ≤ (encBFIn x).length ∧
    x.1.2.length ≤ (encBFIn x).length := by
  have hpar : (encBFPar x.1).length ≤ (encBFIn x).length :=
    length_le_encPair_left encBFPar encUnary x
  have h1 : (encPair encUnary (encList encIdxEdge) x.1.1).length ≤ (encBFPar x.1).length :=
    length_le_encPair_left _ _ x.1
  have hL : (encList encNat x.1.2).length ≤ (encBFPar x.1).length :=
    length_le_encPair_right _ _ x.1
  have hk : x.1.1.1 ≤ (encPair encUnary (encList encIdxEdge) x.1.1).length := by
    have := length_le_encPair_left encUnary (encList encIdxEdge) x.1.1
    simpa only [encUnary_apply, List.length_replicate] using this
  have hm : x.1.1.2.length ≤ (encPair encUnary (encList encIdxEdge) x.1.1).length :=
    (SizedListEncoding.length_le (encA := encIdxEdge) (encL := encList encIdxEdge) x.1.1.2).trans
      (length_le_encPair_right encUnary (encList encIdxEdge) x.1.1)
  have hLlen : x.1.2.length ≤ (encList encNat x.1.2).length :=
    SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) x.1.2
  exact ⟨hk.trans (h1.trans hpar), hm.trans (h1.trans hpar), hL.trans hpar,
    hLlen.trans (hL.trans hpar)⟩

private lemma bf_cubic_bound {k m a b N : ℕ} (hk : k ≤ N) (hm : m ≤ N) (ha : a ≤ N) (hb : b ≤ N) :
    k * (2 * (1 + 2 * (k + a + b) + 1 + k * (2 * m + 1)) + 1) ≤ 30 * (N + 1) ^ 3 := by
  have h1 : k * (2 * (1 + 2 * (k + a + b) + 1 + k * (2 * m + 1)) + 1) ≤
      N * (2 * (1 + 2 * (N + N + N) + 1 + N * (2 * N + 1)) + 1) := by
    gcongr
  have h2 : N * (2 * (1 + 2 * (N + N + N) + 1 + N * (2 * N + 1)) + 1) ≤ 30 * (N + 1) ^ 3 := by
    ring_nf; omega
  exact h1.trans h2

/-- **Polynomial-time computability of integer Bellman–Ford**. -/
theorem computableInPolyTime_bellmanFord :
    ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        bellmanFord x.1.1.1 x.1.1.2 x.1.2 x.2)
      encBFIn encBFTable := by
  have hpar : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => x.1)
      encBFIn encBFPar := ComputableInPolyTime.fst encBFPar encUnary
  have hcount : ComputableInPolyTime (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => x.1.1.1)
      encBFIn encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp'
      ((ComputableInPolyTime.fst (encPair encUnary (encList encIdxEdge)) (encList encNat)).comp'
        hpar)
  have hbound : PolyBounded (fun x => (encBFIn x).length)
      (fun x => 30 * ((encBFIn x).length + 1) ^ 3) :=
    PolyBounded.of_forall_le 30 3 fun _ => le_rfl
  have hstates : ∀ (x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ), ∀ i ≤ x.1.1.1,
      (encBFTable (((fun p dp => bfStep p.1.1 p.1.2 p.2 dp) x.1)^[i]
        (bfInit x.1.1.1 x.2))).length ≤ 30 * ((encBFIn x).length + 1) ^ 3 := by
    intro x i hi
    have ⟨hk, hm, hL, hLlen⟩ := le_encBFIn x
    exact (length_encBFTable_le (bfSize_iter x.1.1.1 x.1.1.2 x.1.2 x.2 i) hi).trans
      (bf_cubic_bound hk hm hL hLlen)
  have hiter := ComputableInPolyTime.iterateWith
    (par := fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => x.1)
    (count := fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => x.1.1.1)
    (init := fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bfInit x.1.1.1 x.2)
    (step := fun p dp => bfStep p.1.1 p.1.2 p.2 dp)
    hpar hcount computableInPolyTime_bfInit computableInPolyTime_bfStep hbound hstates
  have hfun :
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bellmanFord x.1.1.1 x.1.1.2 x.1.2 x.2) =
      fun x => ((fun p dp => bfStep p.1.1 p.1.2 p.2 dp) x.1)^[x.1.1.1] (bfInit x.1.1.1 x.2) :=
    funext fun _ => rfl
  rw [hfun]
  exact hiter

/-- **Polynomial-time computability of single-source distances `bfDist`**. -/
theorem computableInPolyTime_bfDist :
    ComputableInPolyTime
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bfDist x.1.1.1 x.1.1.2 x.1.2 x.2)
      encBFIn (encList (encOption encNat)) := by
  have hmap : ComputableInPolyTime
      (fun dp : BFTable => dp.map fun o => o.map Prod.fst)
      encBFTable (encList (encOption encNat)) := by
    fun_prop
  have hres := hmap.comp' computableInPolyTime_bellmanFord
  have hfun :
      (fun x : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ => bfDist x.1.1.1 x.1.1.2 x.1.2 x.2) =
      fun x => (bellmanFord x.1.1.1 x.1.1.2 x.1.2 x.2).map fun o => o.map Prod.fst :=
    funext fun _ => rfl
  rw [hfun]
  exact hres

/-- **Polynomial-time computability of all-pairs integer shortest-path distances**. -/
theorem computableInPolyTime_allPairsDist :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => allPairsDist p.1.1 p.1.2 p.2)
      encBFPar (encList (encList (encOption encNat))) := by
  have hr : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => List.range p.1.1)
      encBFPar (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      ((ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp'
        (ComputableInPolyTime.fst (encPair encUnary (encList encIdxEdge)) (encList encNat)))
  have hres := ComputableInPolyTime.mapWithInput (encIn := encBFPar) (encA := encUnary)
    (encB := encList (encOption encNat))
    (f := fun p s => bfDist p.1.1 p.1.2 p.2 s) hr computableInPolyTime_bfDist
  have hfun :
      (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => allPairsDist p.1.1 p.1.2 p.2) =
      fun p => (List.range p.1.1).map fun s => bfDist p.1.1 p.1.2 p.2 s :=
    funext fun _ => rfl
  rw [hfun]
  exact hres

/-- **Polynomial-time computability of connected-component reachability `reachComponent`**. -/
theorem computableInPolyTime_reachComponent :
    ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => reachComponent x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList encIdxEdge)) encUnary) (encList encUnary) := by
  let encG := encPair encUnary (encList encIdxEdge)
  let encR := encPair encG encUnary
  have h1 : ComputableInPolyTime (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => x.1) encR encG :=
    ComputableInPolyTime.fst encG encUnary
  have h2 : ComputableInPolyTime (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => x.2) encR encUnary :=
    ComputableInPolyTime.snd encG encUnary
  have hlen : ComputableInPolyTime (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => x.1.2.length)
      encR encUnary :=
    (ComputableInPolyTime.length_list encIdxEdge).comp'
      ((ComputableInPolyTime.snd encUnary (encList encIdxEdge)).comp' h1)
  have hrep : ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => List.replicate x.1.2.length (1 : ℕ))
      encR (encList encNat) :=
    ComputableInPolyTime.replicate hlen
      (ComputableInPolyTime.const (encIn := encR) (encOut := encNat) (1 : ℕ))
  have hin : ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => ((x.1, List.replicate x.1.2.length 1), x.2))
      encR encBFIn :=
    (h1.prod hrep).prod h2
  have hdp := computableInPolyTime_bellmanFord.comp' hin
  dsimp only at hdp
  have hrange : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × BFTable => List.range p.1.1.1)
      (encPair encR encBFTable) (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      ((ComputableInPolyTime.fst encUnary (encList encIdxEdge)).comp'
        ((ComputableInPolyTime.fst encG encUnary).comp'
          (ComputableInPolyTime.fst encR encBFTable)))
  have hpred : ComputableInPolyTime
      (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × BFTable) × ℕ => (q.1.2.getD q.2 none).isSome)
      (encPair (encPair encR encBFTable) encUnary) encBool :=
    ComputableInPolyTime.optionIsSome
      (ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd encR encBFTable).comp'
          (ComputableInPolyTime.fst (encPair encR encBFTable) encUnary))
        (ComputableInPolyTime.snd (encPair encR encBFTable) encUnary) none)
  have hfilter : ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × BFTable =>
        (List.range p.1.1.1).filter fun v => (p.2.getD v none).isSome)
      (encPair encR encBFTable) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange hpred
  have hres := hfilter.comp' ((ComputableInPolyTime.id' (encIn := encR)).prod hdp)
  dsimp only at hres
  have hfun :
      (fun x : (ℕ × List (ℕ × ℕ)) × ℕ => reachComponent x.1.1 x.1.2 x.2) =
      fun x => (List.range x.1.1).filter fun v =>
        ((bellmanFord x.1.1 x.1.2 (List.replicate x.1.2.length 1) x.2).getD v none).isSome :=
    funext fun _ => rfl
  rw [hfun]
  exact hres

end BellmanFordPolyTime

end Papers.arxiv_2602_15015
