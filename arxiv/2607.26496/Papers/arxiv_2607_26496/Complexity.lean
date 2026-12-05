module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Alex Dumitrescu, Paul Flavian Diac,
   "An Efficient Algorithm for Computing Mountain Prominence in Almost Linear Time",
   arXiv:2607.26496, https://arxiv.org/abs/2607.26496, DOI:
   https://doi.org/10.1109/INISTA62901.2024.10683840. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Kruskal.Basic
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Algorithms.Sorting.Counting
public import CslibFrontier.DataStructure.DisjointSet.Spec
public import CslibFrontier.DataStructure.DisjointSet.Tarjan
public import CslibFrontier.DataStructure.DisjointSet.UnionFind
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2607_26496.Defs
public import Papers.arxiv_2607_26496.EdgeList
public import Papers.arxiv_2607_26496.WaterSweep
public import Papers.arxiv_2607_26496.TileTree
public import Papers.arxiv_2607_26496.TileMerge
public import Papers.arxiv_2607_26496.DivideConquer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Analysis and Non-Vacuity Witnesses (Sections III.C, IV.B, V.B)

This module formalizes the algorithmic complexity bounds of Dumitrescu and Diac, *An Efficient
Algorithm for Computing Mountain Prominence in Almost Linear Time* (`arXiv:2607.26496`,
`main.tex`), together with non-vacuity and sharpness witnesses:

1. **Concrete Union-Find Realization and Tarjan `O(m α(n))` Bounds (Section III.C, lines 124–129;
   Section V.B, line 249)**:
   - `waterSweepRun_eq_kruskalScan`: filtering intra-component edges via
     `Cslib.Algorithms.Lean.Kruskal.kruskalScan` preserves `waterSweepRun` identically.
   - `waterSweep_unionFind_tarjan_bound`: running `Cslib.DataStructure.DisjointSet.UnionFind.run`
     (`Batteries.UnionFind` with union by rank and path compression) on
     `kruskalClient (sortEdgesDesc es)` agrees identically with `waterSweep`, represents
     `edgePartition es`, and satisfies both the single-parameter `es.length * (5 * α(n) + 2)` and
     two-parameter `es.length * (5 * α(es.length, n) + 2)` Tarjan step bounds.
   - `kingGrid_waterSweep_tarjan_bound`: on an `r × c` 8-neighbor king grid (`n = r * c` cells,
     `≤ 4 * n` edges), the concrete Union-Find sweep performs at most `4 * n * (5 * α(n) + 2)`
     steps.
   - `tileMerge_unionFind_tarjan_bound`: merging two valid tile summaries with `N` distinct active
     nodes processes at most `2 * N` edges and performs at most `2 * N * (5 * α(n) + 2)` steps
     (and `2 * N * (5 * α(N) + 2)` when indexed on `Fin N`).
2. **Linear-Time Descending Counting Sort (Section III.B–C, lines 107 & 124–126)**:
   - `descBucket`, `descPosition`, `descPosition_bijective`, `descPosition_strictAnti`,
     `descPosition_stable`, `descBucket_sum_counts`: using `Cslib.Algorithms.CountingSort`,
     integer elevations in `[hMin, hMax]` (`H = (hMax - hMin).toNat`) are sorted stably in
     descending order in a single bucket pass over `H + 1` buckets totaling `m` items (`O(m + H)`).
3. **Divide-and-Conquer Complexity (Section V.B, lines 249–252)**:
   - `dqMergeCount`, `dqMergeCount_eq`: Algorithm 1 performs **exactly `T - 1`** tile-tree merges
     on a grid of `T = R * C` tiles (`O(T)`).
   - `dqDepth`, `dqDepth_le_clog`, `dqDepth_le_clog_tiles`: recursion depth is at most
     `Nat.clog 2 (max R C) ≤ Nat.clog 2 T`.
   - `dqSummary_numNodes_le`, `dqTotalNodeVisits`, `dqTotalNodeVisits_le`, `dqMergeCost_le`,
     `dqMergeCost_le_of_linear_tiles`: total node visits across all merges are at most
     `2 * Nat.clog 2 T * N_total`, yielding total merge-phase cost at most
     `(T - 1) * H + 2 * Nat.clog 2 T * N_total * (10 * α(N_total) + 4)`.
4. **Concrete Non-Vacuity and Sharpness Witnesses**:
   - `witnessDEM`, `witnessDEM_outside_strict_upper_bound`, `witnessDEM_dqProminence_exact`:
     a `1 × 2` seamless tiled DEM (`3 × 5` king grid) witnessing genuine cross-tile dominance,
     strict `<` single-tile provisional prominence upper bound, and exact global recovery by
     Algorithm 1 (`dqProminence`).
   - `adversarialTile_outside_peaks_card_ge`: for every `k ≥ 1`, an explicit `(2k + 1) × (2k + 1)`
     8-neighbor king-grid tile having at least `k ^ 2` strictly interior genuine outside peaks
     (`> 2k + 1` for every `k ≥ 3`, backing the note in `README.md` that Section IV.B line 158's
     `< n` bound is empirical on natural terrain rather than worst-case).
-/

public section

namespace Papers.arxiv_2607_26496

open SimpleGraph Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.UnionFind
open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms

/-! ### Part 1: Concrete Union-Find Realization & Tarjan `O(m α(n))` Step Bounds -/

/-- Folding `sweepStep` over any edge list `es` produces the exact same state as folding over its
cycle-free Kruskal spanning-forest sublist `kruskalScan st.part es`. -/
private theorem foldl_sweepStep_eq_kruskalScan {n : ℕ} (h : Fin n → ℤ)
    (es : List (WeightedEdge n ℤ)) (st : SweepState n) :
    es.foldl (sweepStep h) st = (kruskalScan st.part es).foldl (sweepStep h) st := by
  induction es generalizing st with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons, kruskalScan_cons]
    cases hrel : st.part.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte, List.foldl_cons]
      have hpart : (sweepStep h st e).part = st.part.merge e.u e.v :=
        sweepStep_part_of_not_rel h st e hrel
      rw [ih (sweepStep h st e), hpart]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [sweepStep_of_rel h st e hrel]
      exact ih st

/-- Filtering out intra-component edges via `kruskalScan` preserves `waterSweepRun` identically. -/
theorem waterSweepRun_eq_kruskalScan {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) :
    waterSweepRun h B es = waterSweepRun h B (kruskalScan (Partition.discrete n) es) := by
  have h1 : waterSweepRun h B es = es.foldl (sweepStep h) (SweepState.init B) := by
    simpa [waterSweepRun_nil] using waterSweepRun_append h B [] es
  have h2 : waterSweepRun h B (kruskalScan (Partition.discrete n) es) =
      (kruskalScan (Partition.discrete n) es).foldl (sweepStep h) (SweepState.init B) := by
    simpa [waterSweepRun_nil] using
      waterSweepRun_append h B [] (kruskalScan (Partition.discrete n) es)
  rw [h1, h2, ← sweepState_init_part B]
  exact foldl_sweepStep_eq_kruskalScan h es (SweepState.init B)

/-- **Section III.C & V.B — Concrete Union-Find Realization with Tarjan Inverse-Ackermann Bounds**:
Executing `Cslib.DataStructure.DisjointSet.UnionFind.run` (`Batteries.UnionFind` with union by rank
and full path compression) on `kruskalClient (sortEdgesDesc es)`:
1. Produces the exact cycle-filtered edge list giving the identical `waterSweep h B es` result.
2. Ends in a concrete union-find forest representing `edgePartition es`.
3. Performs at most `es.length * (5 * Nat.inverseAckermann n + 2)` abstract pointer/link steps, and
   at most `es.length * (5 * Nat.inverseAckermannTwo es.length n + 2)` steps in the two-parameter
   Tarjan regime. -/
theorem waterSweep_unionFind_tarjan_bound {n : ℕ} (h : Fin n → ℤ) (B : Fin n → Bool)
    (es : List (WeightedEdge n ℤ)) :
    let res := UnionFind.run (UnionFind.init n) (kruskalClient (sortEdgesDesc es))
    waterSweep h B es = waterSweepRun h B res.value ∧
      UnionFind.Rep (edgePartition es) res.state ∧
      total id res.traces ≤ es.length * (5 * Nat.inverseAckermann n + 2) ∧
      total id res.traces ≤ es.length * (5 * Nat.inverseAckermannTwo es.length n + 2) := by
  have h1 := tarjan_run_correct (kruskalClient (sortEdgesDesc es))
  have h2 := tarjan_run_two_param (kruskalClient (sortEdgesDesc es))
  rw [runClient_kruskalClient] at h1 h2
  dsimp only at h1 h2 ⊢
  have hlen : ((sortEdgesDesc es).map fun e ↦ DisjointSet.Op.union e.u e.v).length = es.length := by
    rw [List.length_map, (sortEdgesDesc_perm es).length_eq]
  have hpart : edgePartitionFrom (Partition.discrete n) (sortEdgesDesc es) = edgePartition es :=
    Perm.edgePartition_eq (sortEdgesDesc_perm es)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, waterSweep_eq_waterSweepRun, waterSweepRun_eq_kruskalScan]
  · rw [← hpart]; exact h1.2.1
  · rw [← hlen]; exact h1.2.2.2
  · rw [← hlen]; exact h2.2.2

/-- Helper: `(graphEdges G w).length = G.edgeFinset.card` for any `SimpleGraph (Fin n)`. -/
theorem length_graphEdges {n : ℕ} {W : Type} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → W) :
    (graphEdges G w).length = G.edgeFinset.card := by
  rw [edgeFinset_eq_toFinset_graphEdges G w,
    List.toFinset_card_of_nodup (nodup_map_sym2_graphEdges G w), List.length_map]

/-- The `r × c` 8-neighbor king grid transported to linear cell indices `Fin (r * c)` via
`finProdFinEquiv`. -/
def kingGridFin (r c : ℕ) : SimpleGraph (Fin (r * c)) :=
  SimpleGraph.comap finProdFinEquiv.symm (kingGrid r c)

/-- Decidable adjacency on `kingGridFin r c`. -/
instance instDecidableRelKingGridFinAdj (r c : ℕ) : DecidableRel (kingGridFin r c).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((kingGrid r c).Adj (finProdFinEquiv.symm u) (finProdFinEquiv.symm v)))

/-- Helper: transporting `kingGrid r c` to `Fin (r * c)` via `finProdFinEquiv` preserves the edge
count `≤ 4 * (r * c)`. -/
theorem card_edgeFinset_kingGrid_fin_le (r c : ℕ) :
    (kingGridFin r c).edgeFinset.card ≤ 4 * (r * c) := by
  have hcard : (kingGridFin r c).edgeFinset.card = (kingGrid r c).edgeFinset.card := by
    refine Finset.card_bij (fun z _ ↦ z.map finProdFinEquiv.symm) ?_ ?_ ?_
    · intro z hz
      induction z using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hz ⊢
        exact hz
    · intro z₁ _ z₂ _ heq
      exact Sym2.map.injective finProdFinEquiv.symm.injective heq
    · intro w hw
      induction w using Sym2.ind with
      | _ a b =>
        refine ⟨s(finProdFinEquiv a, finProdFinEquiv b), ?_, ?_⟩
        · simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hw ⊢
          change (kingGrid r c).Adj (finProdFinEquiv.symm (finProdFinEquiv a))
            (finProdFinEquiv.symm (finProdFinEquiv b))
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hw
        · change s(finProdFinEquiv.symm (finProdFinEquiv a),
            finProdFinEquiv.symm (finProdFinEquiv b)) = s(a, b)
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hcard]
  exact kingGrid_card_edgeFinset_le r c

/-- **Section III.C Single-Tile King-Grid Union-Find Complexity (`O(n α(n))`)**:
On an `r × c` 8-neighbor king grid (`n = r * c` cells), running the concrete `Batteries.UnionFind`
water sweep performs at most `4 * (r * c) * (5 * Nat.inverseAckermann (r * c) + 2)` steps. -/
theorem kingGrid_waterSweep_tarjan_bound (r c : ℕ) (h : Fin (r * c) → ℤ)
    (B : Fin (r * c) → Bool) :
    let es := graphEdges (kingGridFin r c) (surfaceWeight h)
    let res := UnionFind.run (UnionFind.init (r * c)) (kruskalClient (sortEdgesDesc es))
    waterSweep h B es = waterSweepRun h B res.value ∧
      total id res.traces ≤ 4 * (r * c) * (5 * Nat.inverseAckermann (r * c) + 2) := by
  intro es res
  have hbound := waterSweep_unionFind_tarjan_bound h B es
  have hlen : es.length ≤ 4 * (r * c) := by
    rw [show es = graphEdges (kingGridFin r c) (surfaceWeight h) from rfl, length_graphEdges]
    exact card_edgeFinset_kingGrid_fin_le r c
  exact ⟨hbound.1, hbound.2.2.1.trans (Nat.mul_le_mul_right _ hlen)⟩

/-- **Section V.B Tile-Merge Union-Find Complexity (`O(N α(n))`)**:
Merging two valid tile summaries `s₁`, `s₂` whose combined active tree nodes have cardinality
`N` processes at most `2 * N` edges, so the concrete `Batteries.UnionFind` sweep performs at most
`2 * N * (5 * Nat.inverseAckermann n + 2)` pointer/link steps. -/
theorem tileMerge_unionFind_tarjan_bound {n : ℕ} {h : Fin n → ℤ}
    {V₁ B₁ : Fin n → Bool} {es₁ : List (WeightedEdge n ℤ)} {s₁ : TileSummary n}
    {V₂ B₂ : Fin n → Bool} {es₂ : List (WeightedEdge n ℤ)} {s₂ : TileSummary n}
    (hs₁ : ValidSummary h V₁ B₁ es₁ s₁) (hs₂ : ValidSummary h V₂ B₂ es₂ s₂)
    (B_out : Fin n → Bool) :
    let N := (Finset.univ.filter fun x : Fin n ↦ (s₁.treeNode x || s₂.treeNode x) = true).card
    let res := UnionFind.run (UnionFind.init n)
      (kruskalClient (sortEdgesDesc (s₁.treeEdges ++ s₂.treeEdges)))
    waterSweep h B_out (s₁.treeEdges ++ s₂.treeEdges) = waterSweepRun h B_out res.value ∧
      total id res.traces ≤ 2 * N * (5 * Nat.inverseAckermann n + 2) := by
  intro N res
  have hbound := waterSweep_unionFind_tarjan_bound h B_out (s₁.treeEdges ++ s₂.treeEdges)
  have hlen : (s₁.treeEdges ++ s₂.treeEdges).length ≤ 2 * N :=
    merge_treeEdges_length_le hs₁ hs₂
  exact ⟨hbound.1, hbound.2.2.1.trans (Nat.mul_le_mul_right _ hlen)⟩

/-! ### Part 2: Linear-Time Descending Counting Sort (Section III.B–C, lines 107 & 126) -/

/-- Reversed non-negative bucket index `(hMax - key i).toNat` for descending counting sort of
integer elevations bounded above by `hMax`. -/
def descBucket (hMax : ℤ) (key : ℕ → ℤ) (i : ℕ) : ℕ :=
  (hMax - key i).toNat

/-- Stable destination index in `0, …, m - 1` produced by descending counting sort on `m` items
with integer keys `key` bounded above by `hMax` (via `Cslib.Algorithms.CountingSort.position`). -/
def descPosition (hMax : ℤ) (key : ℕ → ℤ) (m i : ℕ) : ℕ :=
  CountingSort.position (descBucket hMax key) m i

/-- Every descending counting-sort destination lies in `{0, …, m - 1}`. -/
theorem descPosition_lt (hMax : ℤ) (key : ℕ → ℤ) {m i : ℕ} (hi : i < m) :
    descPosition hMax key m i < m :=
  CountingSort.position_lt (descBucket hMax key) hi

/-- Descending counting sort produces a bijection (permutation) of `Fin m`. -/
theorem descPosition_bijective (hMax : ℤ) (key : ℕ → ℤ) (m : ℕ) :
    Function.Bijective (fun i : Fin m ↦
      (⟨descPosition hMax key m i.val, descPosition_lt hMax key i.isLt⟩ : Fin m)) :=
  CountingSort.position_bijective (descBucket hMax key) m

/-- Descending order: any item with strictly higher elevation `key j < key i ≤ hMax` is placed
strictly earlier by `descPosition`. -/
theorem descPosition_strictAnti (hMax : ℤ) (key : ℕ → ℤ) {m i j : ℕ} (hi : i < m)
    (hi_le : key i ≤ hMax) (hgt : key j < key i) :
    descPosition hMax key m i < descPosition hMax key m j := by
  refine CountingSort.position_lt_key (descBucket hMax key) hi ?_
  unfold descBucket
  omega

/-- Stability: equal-height items preserve their original relative order. -/
theorem descPosition_stable (hMax : ℤ) (key : ℕ → ℤ) (m : ℕ) {i j : ℕ}
    (hij : i < j) (heq : key i = key j) :
    descPosition hMax key m i < descPosition hMax key m j := by
  refine CountingSort.position_lt_same (descBucket hMax key) m hij ?_
  simp [descBucket, heq]

/-- Bucket-sum identity (`O(m + H)` counting pass, Section III.C lines 124–126): for `m` items
with integer elevations in `[hMin, hMax]` and height span `H = (hMax - hMin).toNat`, the counts
across the `H + 1` elevation buckets sum to exactly `m`. -/
theorem descBucket_sum_counts (hMin hMax : ℤ) (key : ℕ → ℤ) (m : ℕ)
    (hbounds : ∀ i < m, hMin ≤ key i ∧ key i ≤ hMax) :
    ∑ b ∈ Finset.range ((hMax - hMin).toNat + 1),
      Nat.count (fun i ↦ descBucket hMax key i = b) m = m := by
  rw [CountingSort.sum_count_eq_count_lt, Nat.count_eq_card_filter_range]
  have hfilt : (Finset.range m).filter (fun i ↦ descBucket hMax key i < (hMax - hMin).toNat + 1) =
      Finset.range m := by
    rw [Finset.filter_eq_self]
    intro i hi
    have hb := hbounds i (Finset.mem_range.mp hi)
    unfold descBucket
    omega
  rw [hfilt, Finset.card_range]

/-! ### Part 3: Divide-and-Conquer Merge Count, Depth, and Total Work (Section V.B) -/

/-- Exact number of `mergeSummaries` calls performed by `dqSummary d minLat maxLat minLon maxLon`
(Algorithm 1, lines 213–245). -/
def dqMergeCount (minLat maxLat minLon maxLon : ℕ) : ℕ :=
  if _hlat : minLat < maxLat then
    if _hlon : minLon < maxLon then
      let mLat := (minLat + maxLat) / 2
      let mLon := (minLon + maxLon) / 2
      dqMergeCount minLat mLat minLon mLon +
        dqMergeCount minLat mLat (mLon + 1) maxLon +
        dqMergeCount (mLat + 1) maxLat minLon mLon +
        dqMergeCount (mLat + 1) maxLat (mLon + 1) maxLon + 3
    else
      let mLat := (minLat + maxLat) / 2
      dqMergeCount minLat mLat minLon maxLon +
        dqMergeCount (mLat + 1) maxLat minLon maxLon + 1
  else if _hlon : minLon < maxLon then
    let mLon := (minLon + maxLon) / 2
    dqMergeCount minLat maxLat minLon mLon +
      dqMergeCount minLat maxLat (mLon + 1) maxLon + 1
  else
    0
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- **Section V.B Exact Merge Count (`T - 1`, `O(T)`, line 249)**:
On a rectangular block of `T = (maxLat - minLat + 1) * (maxLon - minLon + 1)` tiles, Algorithm 1
performs **exactly `T - 1`** tile-tree merges. -/
theorem dqMergeCount_eq (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hc : minLon ≤ maxLon) :
    dqMergeCount minLat maxLat minLon maxLon + 1 =
      (maxLat - minLat + 1) * (maxLon - minLon + 1) := by
  unfold dqMergeCount
  split_ifs with hlat hlon hlon'
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    set mLon := (minLon + maxLon) / 2
    have h1 := dqMergeCount_eq minLat mLat minLon mLon (by omega) (by omega)
    have h2 := dqMergeCount_eq minLat mLat (mLon + 1) maxLon (by omega) (by omega)
    have h3 := dqMergeCount_eq (mLat + 1) maxLat minLon mLon (by omega) (by omega)
    have h4 := dqMergeCount_eq (mLat + 1) maxLat (mLon + 1) maxLon (by omega) (by omega)
    have hlat_split : (mLat - minLat + 1) + (maxLat - (mLat + 1) + 1) = maxLat - minLat + 1 := by
      omega
    have hlon_split : (mLon - minLon + 1) + (maxLon - (mLon + 1) + 1) = maxLon - minLon + 1 := by
      omega
    have hprod :
        (mLat - minLat + 1) * (mLon - minLon + 1) +
        (mLat - minLat + 1) * (maxLon - (mLon + 1) + 1) +
        (maxLat - (mLat + 1) + 1) * (mLon - minLon + 1) +
        (maxLat - (mLat + 1) + 1) * (maxLon - (mLon + 1) + 1) =
        (maxLat - minLat + 1) * (maxLon - minLon + 1) := by
      rw [← hlat_split, ← hlon_split]
      ring
    omega
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    have h1 := dqMergeCount_eq minLat mLat minLon maxLon (by omega) hc
    have h2 := dqMergeCount_eq (mLat + 1) maxLat minLon maxLon (by omega) hc
    have hlat_split : (mLat - minLat + 1) + (maxLat - (mLat + 1) + 1) = maxLat - minLat + 1 := by
      omega
    have hprod :
        (mLat - minLat + 1) * (maxLon - minLon + 1) +
        (maxLat - (mLat + 1) + 1) * (maxLon - minLon + 1) =
        (maxLat - minLat + 1) * (maxLon - minLon + 1) := by
      rw [← Nat.add_mul, hlat_split]
    omega
  · dsimp only
    set mLon := (minLon + maxLon) / 2
    have h1 := dqMergeCount_eq minLat maxLat minLon mLon hr (by omega)
    have h2 := dqMergeCount_eq minLat maxLat (mLon + 1) maxLon hr (by omega)
    have hlon_split : (mLon - minLon + 1) + (maxLon - (mLon + 1) + 1) = maxLon - minLon + 1 := by
      omega
    have hprod :
        (maxLat - minLat + 1) * (mLon - minLon + 1) +
        (maxLat - minLat + 1) * (maxLon - (mLon + 1) + 1) =
        (maxLat - minLat + 1) * (maxLon - minLon + 1) := by
      rw [← Nat.mul_add, hlon_split]
    omega
  · have h1 : maxLat - minLat + 1 = 1 := by omega
    have h2 : maxLon - minLon + 1 = 1 := by omega
    rw [h1, h2]
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- Recursion depth of Algorithm 1 (`dqSummary`) on `[minLat, maxLat] × [minLon, maxLon]`. -/
def dqDepth (minLat maxLat minLon maxLon : ℕ) : ℕ :=
  if _hlat : minLat < maxLat then
    if _hlon : minLon < maxLon then
      let mLat := (minLat + maxLat) / 2
      let mLon := (minLon + maxLon) / 2
      1 + max
        (max (dqDepth minLat mLat minLon mLon) (dqDepth minLat mLat (mLon + 1) maxLon))
        (max (dqDepth (mLat + 1) maxLat minLon mLon) (dqDepth (mLat + 1) maxLat (mLon + 1) maxLon))
    else
      let mLat := (minLat + maxLat) / 2
      1 + max (dqDepth minLat mLat minLon maxLon) (dqDepth (mLat + 1) maxLat minLon maxLon)
  else if _hlon : minLon < maxLon then
    let mLon := (minLon + maxLon) / 2
    1 + max (dqDepth minLat maxLat minLon mLon) (dqDepth minLat maxLat (mLon + 1) maxLon)
  else
    0
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- Helper: halving step for `Nat.clog 2`: if `a ≤ (k + 1) / 2` and `2 ≤ k`, then
`Nat.clog 2 a + 1 ≤ Nat.clog 2 k`. -/
private theorem clog_two_half_add_one_le {a k : ℕ} (hk : 2 ≤ k) (ha : a ≤ (k + 1) / 2) :
    Nat.clog 2 a + 1 ≤ Nat.clog 2 k := by
  rw [Nat.clog_of_two_le (by norm_num) hk]
  exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

/-- Recursion depth of Algorithm 1 is at most `Nat.clog 2 (max R C)`. -/
theorem dqDepth_le_clog (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hc : minLon ≤ maxLon) :
    dqDepth minLat maxLat minLon maxLon ≤
      Nat.clog 2 (max (maxLat - minLat + 1) (maxLon - minLon + 1)) := by
  unfold dqDepth
  split_ifs with hlat hlon hlon'
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    set mLon := (minLon + maxLon) / 2
    set K := max (maxLat - minLat + 1) (maxLon - minLon + 1)
    have hK : 2 ≤ K := by omega
    have h1 := dqDepth_le_clog minLat mLat minLon mLon (by omega) (by omega)
    have h2 := dqDepth_le_clog minLat mLat (mLon + 1) maxLon (by omega) (by omega)
    have h3 := dqDepth_le_clog (mLat + 1) maxLat minLon mLon (by omega) (by omega)
    have h4 := dqDepth_le_clog (mLat + 1) maxLat (mLon + 1) maxLon (by omega) (by omega)
    have hb1 : max (mLat - minLat + 1) (mLon - minLon + 1) ≤ (K + 1) / 2 := by omega
    have hb2 : max (mLat - minLat + 1) (maxLon - (mLon + 1) + 1) ≤ (K + 1) / 2 := by omega
    have hb3 : max (maxLat - (mLat + 1) + 1) (mLon - minLon + 1) ≤ (K + 1) / 2 := by omega
    have hb4 : max (maxLat - (mLat + 1) + 1) (maxLon - (mLon + 1) + 1) ≤ (K + 1) / 2 := by omega
    have hc1 := (Nat.add_le_add_right (h1.trans (Nat.clog_mono_right 2 hb1)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    have hc2 := (Nat.add_le_add_right (h2.trans (Nat.clog_mono_right 2 hb2)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    have hc3 := (Nat.add_le_add_right (h3.trans (Nat.clog_mono_right 2 hb3)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    have hc4 := (Nat.add_le_add_right (h4.trans (Nat.clog_mono_right 2 hb4)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    omega
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    set K := max (maxLat - minLat + 1) (maxLon - minLon + 1)
    have hK : 2 ≤ K := by omega
    have h1 := dqDepth_le_clog minLat mLat minLon maxLon (by omega) hc
    have h2 := dqDepth_le_clog (mLat + 1) maxLat minLon maxLon (by omega) hc
    have hb1 : max (mLat - minLat + 1) (maxLon - minLon + 1) ≤ (K + 1) / 2 := by omega
    have hb2 : max (maxLat - (mLat + 1) + 1) (maxLon - minLon + 1) ≤ (K + 1) / 2 := by omega
    have hc1 := (Nat.add_le_add_right (h1.trans (Nat.clog_mono_right 2 hb1)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    have hc2 := (Nat.add_le_add_right (h2.trans (Nat.clog_mono_right 2 hb2)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    omega
  · dsimp only
    set mLon := (minLon + maxLon) / 2
    set K := max (maxLat - minLat + 1) (maxLon - minLon + 1)
    have hK : 2 ≤ K := by omega
    have h1 := dqDepth_le_clog minLat maxLat minLon mLon hr (by omega)
    have h2 := dqDepth_le_clog minLat maxLat (mLon + 1) maxLon hr (by omega)
    have hb1 : max (maxLat - minLat + 1) (mLon - minLon + 1) ≤ (K + 1) / 2 := by omega
    have hb2 : max (maxLat - minLat + 1) (maxLon - (mLon + 1) + 1) ≤ (K + 1) / 2 := by omega
    have hc1 := (Nat.add_le_add_right (h1.trans (Nat.clog_mono_right 2 hb1)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    have hc2 := (Nat.add_le_add_right (h2.trans (Nat.clog_mono_right 2 hb2)) 1).trans
      (clog_two_half_add_one_le hK le_rfl)
    omega
  · exact Nat.zero_le _
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- Corollary: recursion depth of Algorithm 1 is at most `Nat.clog 2 T` where `T` is the number
of tiles. -/
theorem dqDepth_le_clog_tiles (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hc : minLon ≤ maxLon) :
    dqDepth minLat maxLat minLon maxLon ≤
      Nat.clog 2 ((maxLat - minLat + 1) * (maxLon - minLon + 1)) := by
  refine (dqDepth_le_clog minLat maxLat minLon maxLon hr hc).trans (Nat.clog_mono_right 2 ?_)
  have h1 : 1 ≤ maxLat - minLat + 1 := Nat.succ_pos _
  have h2 : 1 ≤ maxLon - minLon + 1 := Nat.succ_pos _
  exact max_le (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_left _ h1)

/-- Number of active tree nodes produced by the single-tile water sweep on tile `(r, c)`. -/
def leafTileNodes (d : TiledDEM) (r c : ℕ) : ℕ :=
  (buildTileSummary d.height (d.rectBoundary r r c c) (d.rectEdges r r c c)).numNodes

/-- Sum of initial single-tile active tree node counts across all tiles in
`[minLat, maxLat] × [minLon, maxLon]`. -/
def tileNodeSum (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc minLat maxLat, ∑ c ∈ Finset.Icc minLon maxLon, leafTileNodes d r c

/-- Helper: splitting a `Finset.Icc` sum at midpoint `m` (`a ≤ m < b`). -/
private theorem sum_Icc_split (f : ℕ → ℕ) {a m b : ℕ} (h1 : a ≤ m) (h2 : m < b) :
    (∑ x ∈ Finset.Icc a m, f x) + (∑ x ∈ Finset.Icc (m + 1) b, f x) =
      ∑ x ∈ Finset.Icc a b, f x := by
  have hdisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc a m ∪ Finset.Icc (m + 1) b = Finset.Icc a b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← Finset.sum_union hdisj, hunion]

private theorem tileNodeSum_split_horiz (d : TiledDEM) {r₁ r₂ c₁ mLon c₂ : ℕ}
    (hc₁ : c₁ ≤ mLon) (hm : mLon < c₂) :
    tileNodeSum d r₁ r₂ c₁ mLon + tileNodeSum d r₁ r₂ (mLon + 1) c₂ =
      tileNodeSum d r₁ r₂ c₁ c₂ := by
  unfold tileNodeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ sum_Icc_split _ hc₁ hm

private theorem tileNodeSum_split_vert (d : TiledDEM) {r₁ mLat r₂ c₁ c₂ : ℕ}
    (hr₁ : r₁ ≤ mLat) (hm : mLat < r₂) :
    tileNodeSum d r₁ mLat c₁ c₂ + tileNodeSum d (mLat + 1) r₂ c₁ c₂ =
      tileNodeSum d r₁ r₂ c₁ c₂ :=
  sum_Icc_split _ hr₁ hm

/-- Surviving active tree nodes in `dqSummary d minLat maxLat minLon maxLon` never exceed the sum
of initial leaf tile tree nodes `tileNodeSum d minLat maxLat minLon maxLon`. -/
theorem dqSummary_numNodes_le (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hr₂ : maxLat < d.numRows)
    (hc : minLon ≤ maxLon) (hc₂ : maxLon < d.numCols) :
    (dqSummary d minLat maxLat minLon maxLon).numNodes ≤
      tileNodeSum d minLat maxLat minLon maxLon := by
  by_cases hlat : minLat < maxLat
  · by_cases hlon : minLon < maxLon
    · rw [dqSummary_quad d hlat hlon]
      dsimp only
      set mLat := (minLat + maxLat) / 2
      set mLon := (minLon + maxLon) / 2
      have h1 : minLat ≤ mLat := by omega
      have h2 : mLat < maxLat := by omega
      have h3 : minLon ≤ mLon := by omega
      have h4 : mLon < maxLon := by omega
      have huL := dqSummary_valid d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
      have huR := dqSummary_valid d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
      have hup_v := (validSummary_mergeSummaries
        (d.rect_gluingSpec_horiz h1 (by omega) h3 h4 hc₂) huL huR).congr
        (d.rectMask_union_horiz h3 h4) (d.rectEdges_append_horiz_mem_iff h3 h4)
      have hdL := dqSummary_valid d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
      have hdR := dqSummary_valid d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂
        (by omega) hc₂
      have hdown_v := (validSummary_mergeSummaries
        (d.rect_gluingSpec_horiz (by omega) hr₂ h3 h4 hc₂) hdL hdR).congr
        (d.rectMask_union_horiz h3 h4) (d.rectEdges_append_horiz_mem_iff h3 h4)
      have hup_n := mergeSummaries_numNodes_le (d.rect_gluingSpec_horiz h1 (by omega) h3 h4 hc₂)
        huL huR
      have hdown_n := mergeSummaries_numNodes_le (d.rect_gluingSpec_horiz (by omega) hr₂ h3 h4 hc₂)
        hdL hdR
      have hall_n := mergeSummaries_numNodes_le (d.rect_gluingSpec_vert h1 h2 hr₂ hc hc₂)
        hup_v hdown_v
      have ih1 := dqSummary_numNodes_le d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
      have ih2 := dqSummary_numNodes_le d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
      have ih3 := dqSummary_numNodes_le d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
      have ih4 := dqSummary_numNodes_le d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂
        (by omega) hc₂
      rw [← tileNodeSum_split_vert d h1 h2, ← tileNodeSum_split_horiz d h3 h4,
        ← tileNodeSum_split_horiz d h3 h4]
      omega
    · rw [dqSummary_vert d hlat hlon]
      dsimp only
      set mLat := (minLat + maxLat) / 2
      have h1 : minLat ≤ mLat := by omega
      have h2 : mLat < maxLat := by omega
      have hup := dqSummary_valid d minLat mLat minLon maxLon h1 (by omega) hc hc₂
      have hdown := dqSummary_valid d (mLat + 1) maxLat minLon maxLon (by omega) hr₂ hc hc₂
      have hm := mergeSummaries_numNodes_le (d.rect_gluingSpec_vert h1 h2 hr₂ hc hc₂) hup hdown
      have ih1 := dqSummary_numNodes_le d minLat mLat minLon maxLon h1 (by omega) hc hc₂
      have ih2 := dqSummary_numNodes_le d (mLat + 1) maxLat minLon maxLon (by omega) hr₂ hc hc₂
      rw [← tileNodeSum_split_vert d h1 h2]
      omega
  · by_cases hlon : minLon < maxLon
    · rw [dqSummary_horiz d hlat hlon]
      dsimp only
      set mLon := (minLon + maxLon) / 2
      have h3 : minLon ≤ mLon := by omega
      have h4 : mLon < maxLon := by omega
      have hL := dqSummary_valid d minLat maxLat minLon mLon hr hr₂ h3 (by omega)
      have hR := dqSummary_valid d minLat maxLat (mLon + 1) maxLon hr hr₂ (by omega) hc₂
      have hm := mergeSummaries_numNodes_le (d.rect_gluingSpec_horiz hr hr₂ h3 h4 hc₂) hL hR
      have ih1 := dqSummary_numNodes_le d minLat maxLat minLon mLon hr hr₂ h3 (by omega)
      have ih2 := dqSummary_numNodes_le d minLat maxLat (mLon + 1) maxLon hr hr₂ (by omega) hc₂
      rw [← tileNodeSum_split_horiz d h3 h4]
      omega
    · rw [dqSummary_base d hlat hlon]
      have hr_eq : minLat = maxLat := by omega
      have hc_eq : minLon = maxLon := by omega
      subst hr_eq; subst hc_eq
      simp [tileNodeSum, leafTileNodes]
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- Total number of input tree nodes (`s₁.numNodes + s₂.numNodes`) processed across all
`mergeSummaries` invocations in `dqSummary d minLat maxLat minLon maxLon`. -/
def dqTotalNodeVisits (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ) : ℕ :=
  if _hlat : minLat < maxLat then
    if _hlon : minLon < maxLon then
      let mLat := (minLat + maxLat) / 2
      let mLon := (minLon + maxLon) / 2
      let uL := dqSummary d minLat mLat minLon mLon
      let uR := dqSummary d minLat mLat (mLon + 1) maxLon
      let up := mergeSummaries d.height (d.rectBoundary minLat mLat minLon maxLon) uL uR
      let dL := dqSummary d (mLat + 1) maxLat minLon mLon
      let dR := dqSummary d (mLat + 1) maxLat (mLon + 1) maxLon
      let down := mergeSummaries d.height (d.rectBoundary (mLat + 1) maxLat minLon maxLon) dL dR
      dqTotalNodeVisits d minLat mLat minLon mLon +
        dqTotalNodeVisits d minLat mLat (mLon + 1) maxLon +
        dqTotalNodeVisits d (mLat + 1) maxLat minLon mLon +
        dqTotalNodeVisits d (mLat + 1) maxLat (mLon + 1) maxLon +
        (uL.numNodes + uR.numNodes) + (dL.numNodes + dR.numNodes) +
        (up.numNodes + down.numNodes)
    else
      let mLat := (minLat + maxLat) / 2
      let up := dqSummary d minLat mLat minLon maxLon
      let down := dqSummary d (mLat + 1) maxLat minLon maxLon
      dqTotalNodeVisits d minLat mLat minLon maxLon +
        dqTotalNodeVisits d (mLat + 1) maxLat minLon maxLon +
        (up.numNodes + down.numNodes)
  else if _hlon : minLon < maxLon then
    let mLon := (minLon + maxLon) / 2
    let left := dqSummary d minLat maxLat minLon mLon
    let right := dqSummary d minLat maxLat (mLon + 1) maxLon
    dqTotalNodeVisits d minLat maxLat minLon mLon +
      dqTotalNodeVisits d minLat maxLat (mLon + 1) maxLon +
      (left.numNodes + right.numNodes)
  else
    0
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- **Section V.B Total Node-Visit Bound (`≤ 2 * depth * N_total`, line 251)**:
Every leaf tree node participates in at most `2` merges per level of Algorithm 1's recursion tree,
so total node visits across all merges are at most `2 * dqDepth * tileNodeSum`. -/
theorem dqTotalNodeVisits_le (d : TiledDEM) (minLat maxLat minLon maxLon : ℕ)
    (hr : minLat ≤ maxLat) (hr₂ : maxLat < d.numRows)
    (hc : minLon ≤ maxLon) (hc₂ : maxLon < d.numCols) :
    dqTotalNodeVisits d minLat maxLat minLon maxLon ≤
      2 * dqDepth minLat maxLat minLon maxLon * tileNodeSum d minLat maxLat minLon maxLon := by
  unfold dqTotalNodeVisits dqDepth
  split_ifs with hlat hlon hlon'
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    set mLon := (minLon + maxLon) / 2
    have h1 : minLat ≤ mLat := by omega
    have h2 : mLat < maxLat := by omega
    have h3 : minLon ≤ mLon := by omega
    have h4 : mLon < maxLon := by omega
    have huL_v := dqSummary_valid d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
    have huR_v := dqSummary_valid d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
    have hdL_v := dqSummary_valid d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
    have hdR_v := dqSummary_valid d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂
      (by omega) hc₂
    have hn1 := dqSummary_numNodes_le d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
    have hn2 := dqSummary_numNodes_le d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
    have hn3 := dqSummary_numNodes_le d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
    have hn4 := dqSummary_numNodes_le d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂
      (by omega) hc₂
    have hup_n := mergeSummaries_numNodes_le (d.rect_gluingSpec_horiz h1 (by omega) h3 h4 hc₂)
      huL_v huR_v
    have hdown_n := mergeSummaries_numNodes_le (d.rect_gluingSpec_horiz (by omega) hr₂ h3 h4 hc₂)
      hdL_v hdR_v
    have ih1 := dqTotalNodeVisits_le d minLat mLat minLon mLon h1 (by omega) h3 (by omega)
    have ih2 := dqTotalNodeVisits_le d minLat mLat (mLon + 1) maxLon h1 (by omega) (by omega) hc₂
    have ih3 := dqTotalNodeVisits_le d (mLat + 1) maxLat minLon mLon (by omega) hr₂ h3 (by omega)
    have ih4 := dqTotalNodeVisits_le d (mLat + 1) maxLat (mLon + 1) maxLon (by omega) hr₂
      (by omega) hc₂
    let D := max
      (max (dqDepth minLat mLat minLon mLon) (dqDepth minLat mLat (mLon + 1) maxLon))
      (max (dqDepth (mLat + 1) maxLat minLon mLon) (dqDepth (mLat + 1) maxLat (mLon + 1) maxLon))
    have hd1 : dqDepth minLat mLat minLon mLon ≤ D :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hd2 : dqDepth minLat mLat (mLon + 1) maxLon ≤ D :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hd3 : dqDepth (mLat + 1) maxLat minLon mLon ≤ D :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hd4 : dqDepth (mLat + 1) maxLat (mLon + 1) maxLon ≤ D :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hsplit : tileNodeSum d minLat mLat minLon mLon +
        tileNodeSum d minLat mLat (mLon + 1) maxLon +
        tileNodeSum d (mLat + 1) maxLat minLon mLon +
        tileNodeSum d (mLat + 1) maxLat (mLon + 1) maxLon =
        tileNodeSum d minLat maxLat minLon maxLon := by
      rw [← tileNodeSum_split_vert d h1 h2, ← tileNodeSum_split_horiz d h3 h4,
        ← tileNodeSum_split_horiz d h3 h4]
      omega
    have hrec_le :
        dqTotalNodeVisits d minLat mLat minLon mLon +
        dqTotalNodeVisits d minLat mLat (mLon + 1) maxLon +
        dqTotalNodeVisits d (mLat + 1) maxLat minLon mLon +
        dqTotalNodeVisits d (mLat + 1) maxLat (mLon + 1) maxLon ≤
        2 * D * tileNodeSum d minLat maxLat minLon maxLon := by
      have c1 := ih1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd1))
      have c2 := ih2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd2))
      have c3 := ih3.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd3))
      have c4 := ih4.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd4))
      rw [← hsplit, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      omega
    have hstep_le :
        (dqSummary d minLat mLat minLon mLon).numNodes +
        (dqSummary d minLat mLat (mLon + 1) maxLon).numNodes +
        ((dqSummary d (mLat + 1) maxLat minLon mLon).numNodes +
         (dqSummary d (mLat + 1) maxLat (mLon + 1) maxLon).numNodes) +
        ((mergeSummaries d.height (d.rectBoundary minLat mLat minLon maxLon)
            (dqSummary d minLat mLat minLon mLon)
            (dqSummary d minLat mLat (mLon + 1) maxLon)).numNodes +
         (mergeSummaries d.height (d.rectBoundary (mLat + 1) maxLat minLon maxLon)
            (dqSummary d (mLat + 1) maxLat minLon mLon)
            (dqSummary d (mLat + 1) maxLat (mLon + 1) maxLon)).numNodes) ≤
        2 * tileNodeSum d minLat maxLat minLon maxLon := by
      omega
    have hmul : 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon =
        2 * D * tileNodeSum d minLat maxLat minLon maxLon +
        2 * tileNodeSum d minLat maxLat minLon maxLon := by
      ring
    change _ ≤ 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon
    rw [hmul]
    omega
  · dsimp only
    set mLat := (minLat + maxLat) / 2
    have h1 : minLat ≤ mLat := by omega
    have h2 : mLat < maxLat := by omega
    have hn1 := dqSummary_numNodes_le d minLat mLat minLon maxLon h1 (by omega) hc hc₂
    have hn2 := dqSummary_numNodes_le d (mLat + 1) maxLat minLon maxLon (by omega) hr₂ hc hc₂
    have ih1 := dqTotalNodeVisits_le d minLat mLat minLon maxLon h1 (by omega) hc hc₂
    have ih2 := dqTotalNodeVisits_le d (mLat + 1) maxLat minLon maxLon (by omega) hr₂ hc hc₂
    let D := max (dqDepth minLat mLat minLon maxLon) (dqDepth (mLat + 1) maxLat minLon maxLon)
    have hd1 : dqDepth minLat mLat minLon maxLon ≤ D := le_max_left _ _
    have hd2 : dqDepth (mLat + 1) maxLat minLon maxLon ≤ D := le_max_right _ _
    have c1 := ih1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd1))
    have c2 := ih2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd2))
    have hsplit := tileNodeSum_split_vert d (c₁ := minLon) (c₂ := maxLon) h1 h2
    have hmul : 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon =
        2 * D * tileNodeSum d minLat maxLat minLon maxLon +
        2 * tileNodeSum d minLat maxLat minLon maxLon := by
      ring
    change _ ≤ 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon
    rw [hmul, ← hsplit, Nat.mul_add]
    omega
  · dsimp only
    set mLon := (minLon + maxLon) / 2
    have h3 : minLon ≤ mLon := by omega
    have h4 : mLon < maxLon := by omega
    have hn1 := dqSummary_numNodes_le d minLat maxLat minLon mLon hr hr₂ h3 (by omega)
    have hn2 := dqSummary_numNodes_le d minLat maxLat (mLon + 1) maxLon hr hr₂ (by omega) hc₂
    have ih1 := dqTotalNodeVisits_le d minLat maxLat minLon mLon hr hr₂ h3 (by omega)
    have ih2 := dqTotalNodeVisits_le d minLat maxLat (mLon + 1) maxLon hr hr₂ (by omega) hc₂
    let D := max (dqDepth minLat maxLat minLon mLon) (dqDepth minLat maxLat (mLon + 1) maxLon)
    have hd1 : dqDepth minLat maxLat minLon mLon ≤ D := le_max_left _ _
    have hd2 : dqDepth minLat maxLat (mLon + 1) maxLon ≤ D := le_max_right _ _
    have c1 := ih1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd1))
    have c2 := ih2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hd2))
    have hsplit := tileNodeSum_split_horiz d (r₁ := minLat) (r₂ := maxLat) h3 h4
    have hmul : 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon =
        2 * D * tileNodeSum d minLat maxLat minLon maxLon +
        2 * tileNodeSum d minLat maxLat minLon maxLon := by
      ring
    change _ ≤ 2 * (1 + D) * tileNodeSum d minLat maxLat minLon maxLon
    rw [hmul, ← hsplit, Nat.mul_add]
    omega
  · exact Nat.zero_le _
termination_by (maxLat - minLat) + (maxLon - minLon)
decreasing_by all_goals omega

/-- **Section V.B Combined Merge-Phase Complexity Bound (lines 249–252)**:
For a tiled DEM `d` with `T = d.numRows * d.numCols` tiles, elevation span `H`, and total initial
tile-tree node count `N_total = tileNodeSum d 0 (d.numRows - 1) 0 (d.numCols - 1)`:
the total bucket-sort + Tarjan Union-Find merge cost
`dqMergeCount * H + dqTotalNodeVisits * (2 * (5 * α(N_total) + 2))` across all `T - 1` merges of
Algorithm 1 is bounded by
`(T - 1) * H + 2 * Nat.clog 2 T * N_total * (10 * Nat.inverseAckermann N_total + 4)`. -/
theorem dqMergeCost_le (d : TiledDEM) (H : ℕ) :
    let T := d.numRows * d.numCols
    let N_total := tileNodeSum d 0 (d.numRows - 1) 0 (d.numCols - 1)
    dqMergeCount 0 (d.numRows - 1) 0 (d.numCols - 1) * H +
        dqTotalNodeVisits d 0 (d.numRows - 1) 0 (d.numCols - 1) *
          (2 * (5 * Nat.inverseAckermann N_total + 2)) ≤
      (T - 1) * H +
        2 * Nat.clog 2 T * N_total * (10 * Nat.inverseAckermann N_total + 4) := by
  intro T N_total
  have hR := d.hR
  have hC := d.hC
  have hT_eq : (d.numRows - 1 - 0 + 1) * (d.numCols - 1 - 0 + 1) = T := by
    change (d.numRows - 1 - 0 + 1) * (d.numCols - 1 - 0 + 1) = d.numRows * d.numCols
    have h1 : d.numRows - 1 - 0 + 1 = d.numRows := by omega
    have h2 : d.numCols - 1 - 0 + 1 = d.numCols := by omega
    rw [h1, h2]
  have hmc : dqMergeCount 0 (d.numRows - 1) 0 (d.numCols - 1) = T - 1 := by
    have h := dqMergeCount_eq 0 (d.numRows - 1) 0 (d.numCols - 1) (Nat.zero_le _) (Nat.zero_le _)
    rw [hT_eq] at h
    omega
  have hdep : dqDepth 0 (d.numRows - 1) 0 (d.numCols - 1) ≤ Nat.clog 2 T := by
    have h := dqDepth_le_clog_tiles 0 (d.numRows - 1) 0 (d.numCols - 1)
      (Nat.zero_le _) (Nat.zero_le _)
    rwa [hT_eq] at h
  have hvis := dqTotalNodeVisits_le d 0 (d.numRows - 1) 0 (d.numCols - 1)
    (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
  have hvis2 : dqTotalNodeVisits d 0 (d.numRows - 1) 0 (d.numCols - 1) ≤
      2 * Nat.clog 2 T * N_total :=
    hvis.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdep))
  have h2 : 2 * (5 * Nat.inverseAckermann N_total + 2) =
      10 * Nat.inverseAckermann N_total + 4 := by omega
  rw [hmc, h2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hvis2) _

/-- Specialization of `dqMergeCost_le` when every tile's tree has at most `B_tile` nodes (e.g.,
`B_tile = c * n` for natural terrain on `n × n` tiles, Section V.B line 251):
`N_total ≤ T * B_tile` and total merge cost is at most
`(T - 1) * H + 2 * Nat.clog 2 T * (T * B_tile) * (10 * α(T * B_tile) + 4)`. -/
theorem dqMergeCost_le_of_tile_bound (d : TiledDEM) (H B_tile : ℕ)
    (htile : ∀ r < d.numRows, ∀ c < d.numCols, leafTileNodes d r c ≤ B_tile) :
    let T := d.numRows * d.numCols
    let N_total := tileNodeSum d 0 (d.numRows - 1) 0 (d.numCols - 1)
    N_total ≤ T * B_tile ∧
      dqMergeCount 0 (d.numRows - 1) 0 (d.numCols - 1) * H +
          dqTotalNodeVisits d 0 (d.numRows - 1) 0 (d.numCols - 1) *
            (2 * (5 * Nat.inverseAckermann N_total + 2)) ≤
        (T - 1) * H +
          2 * Nat.clog 2 T * (T * B_tile) * (10 * Nat.inverseAckermann (T * B_tile) + 4) := by
  intro T N_total
  have hR := d.hR
  have hC := d.hC
  have hN : N_total ≤ T * B_tile := by
    unfold N_total tileNodeSum
    calc
      ∑ r ∈ Finset.Icc 0 (d.numRows - 1),
          ∑ c ∈ Finset.Icc 0 (d.numCols - 1), leafTileNodes d r c
          ≤ ∑ _r ∈ Finset.Icc 0 (d.numRows - 1),
              ∑ _c ∈ Finset.Icc 0 (d.numCols - 1), B_tile := by
        refine Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun c hc ↦ ?_
        simp only [Finset.mem_Icc] at hr hc
        exact htile r (by omega) c (by omega)
      _ = (Finset.Icc 0 (d.numRows - 1)).card *
            ((Finset.Icc 0 (d.numCols - 1)).card * B_tile) := by
        simp [Finset.sum_const, smul_eq_mul]
      _ = T * B_tile := by
        simp only [Nat.card_Icc, Nat.sub_zero]
        have h1 : d.numRows - 1 + 1 = d.numRows := by omega
        have h2 : d.numCols - 1 + 1 = d.numCols := by omega
        rw [h1, h2, Nat.mul_assoc]
  have hbase := dqMergeCost_le d H
  have hα : Nat.inverseAckermann N_total ≤ Nat.inverseAckermann (T * B_tile) :=
    Nat.inverseAckermann_mono hN
  dsimp only [T, N_total] at hN hα hbase ⊢
  refine ⟨hN, hbase.trans (Nat.add_le_add_left ?_ _)⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) (by omega)

/-! ### Part 4: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Concrete `1 × 2` seamless tiled DEM (`tileH = tileW = 2`, total `3 × 5 = 15` cells) witnessing
cross-tile dominance across the shared seam column `col = 2`:
- Row 0 and Row 2 have constant elevation `1`.
- Row 1 has elevations `[1, 8, 5, 10, 1]`: a local peak of height `8` at `(1, 1)` (left tile
  interior), a saddle of height `5` on the shared seam `(1, 2)`, and a taller peak of height `10`
  at `(1, 3)` (right tile interior). -/
def witnessDEM : TiledDEM where
  numRows := 1
  numCols := 2
  tileH := 2
  tileW := 2
  hR := Nat.one_pos
  hC := Nat.zero_lt_two
  hH := Nat.zero_lt_two
  hW := Nat.zero_lt_two
  height := fun x ↦
    let p := finProdFinEquiv.symm x
    if p.1.val = 1 ∧ p.2.val = 1 then 8
    else if p.1.val = 1 ∧ p.2.val = 2 then 5
    else if p.1.val = 1 ∧ p.2.val = 3 then 10
    else 1

/-- Left-tile interior peak `(1, 1)` (height `8`) of `witnessDEM`. -/
def witnessPeakL : Fin witnessDEM.totalCells :=
  witnessDEM.cell ⟨1, by decide⟩ ⟨1, by decide⟩

/-- Seam col `(1, 2)` (height `5`) of `witnessDEM`. -/
def witnessCol : Fin witnessDEM.totalCells :=
  witnessDEM.cell ⟨1, by decide⟩ ⟨2, by decide⟩

/-- Right-tile global maximum `(1, 3)` (height `10`) of `witnessDEM`. -/
def witnessPeakR : Fin witnessDEM.totalCells :=
  witnessDEM.cell ⟨1, by decide⟩ ⟨3, by decide⟩

/-- Non-vacuity and sharpness witness on `witnessDEM`:
1. `witnessPeakL` is a genuine strict local peak (`IsPeak`) strictly inside the left tile (not on
   the left tile boundary) and `witnessPeakR` is the unique global maximum.
2. In the left tile alone, `witnessPeakL` is an **outside peak** with single-tile prominence `8`.
3. Globally across the seam `witnessCol` (height `5`), `witnessPeakL` has exact global prominence
   `3 = 8 - 5 < 8` (witnessing strict inequality in Section IV.A's upper bound), and Algorithm 1
   (`dqProminence witnessDEM`) recovers the exact values `3` for `witnessPeakL` and `10` for
   `witnessPeakR`. -/
theorem witnessDEM_nonvacuous_and_sharp :
    IsPeak witnessDEM.globalGraph witnessDEM.height witnessPeakL ∧
      witnessDEM.rectBoundary 0 0 0 0 witnessPeakL = false ∧
      (buildTileSummary witnessDEM.height (witnessDEM.rectBoundary 0 0 0 0)
        (witnessDEM.rectEdges 0 0 0 0)).treeNode witnessPeakL = true ∧
      dqProminence witnessDEM witnessPeakL = 3 ∧
      dqProminence witnessDEM witnessPeakR = 10 := by
  have hh_eq : ∀ x : Fin witnessDEM.totalCells,
      witnessDEM.height x =
        if witnessDEM.rowOf x = 1 ∧ witnessDEM.colOf x = 1 then 8
        else if witnessDEM.rowOf x = 1 ∧ witnessDEM.colOf x = 2 then 5
        else if witnessDEM.rowOf x = 1 ∧ witnessDEM.colOf x = 3 then 10
        else 1 := fun x ↦ by
    simp only [TiledDEM.rowOf_eq_fst, TiledDEM.colOf_eq_snd]
    rfl
  have hrL : witnessDEM.rowOf witnessPeakL = 1 := witnessDEM.rowOf_cell _ _
  have hcL : witnessDEM.colOf witnessPeakL = 1 := witnessDEM.colOf_cell _ _
  have hrC : witnessDEM.rowOf witnessCol = 1 := witnessDEM.rowOf_cell _ _
  have hcC : witnessDEM.colOf witnessCol = 2 := witnessDEM.colOf_cell _ _
  have hrR : witnessDEM.rowOf witnessPeakR = 1 := witnessDEM.rowOf_cell _ _
  have hcR : witnessDEM.colOf witnessPeakR = 3 := witnessDEM.colOf_cell _ _
  have hhL : witnessDEM.height witnessPeakL = 8 := by simp [hh_eq, hrL, hcL]
  have hhC : witnessDEM.height witnessCol = 5 := by simp [hh_eq, hrC, hcC]
  have hhR : witnessDEM.height witnessPeakR = 10 := by simp [hh_eq, hrR, hcR]
  have hnb_le5 : ∀ v : Fin witnessDEM.totalCells,
      witnessDEM.globalGraph.Adj witnessPeakL v → witnessDEM.height v ≤ 5 := by
    intro v hadj
    rw [witnessDEM.globalGraph_adj_iff, hrL, hcL] at hadj
    rw [hh_eq]
    split_ifs with h1 h2 h3
    · exfalso
      apply hadj.1
      rw [← witnessDEM.cell_rowOf_colOf v]
      simp only [witnessPeakL]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    · omega
    · omega
    · omega
  have hpeakL : IsPeak witnessDEM.globalGraph witnessDEM.height witnessPeakL := by
    rw [isPeak_iff]
    intro v hadj
    have := hnb_le5 v hadj
    omega
  have hnbL : witnessDEM.rectBoundary 0 0 0 0 witnessPeakL = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    have hbd := ((witnessDEM.rectBoundary_eq_true 0 0 0 0 witnessPeakL).mp hb).2
    rw [hrL, hcL] at hbd
    change 1 = 0 * 2 ∨ 1 = (0 + 1) * 2 ∨ 1 = 0 * 2 ∨ 1 = (0 + 1) * 2 at hbd
    omega
  have hvalidL := validSummary_buildTileSummary
    (witnessDEM.rect_validRegion (r₁ := 0) (r₂ := 0) (c₁ := 0) (c₂ := 0)
      le_rfl Nat.one_pos le_rfl Nat.zero_lt_two)
  -- In the left tile, `witnessPeakL` has the maximum height `8` among all left-tile cells!
  have hmaxL : ∀ y : Fin witnessDEM.totalCells,
      witnessDEM.rectMask 0 0 0 0 y = true → ¬ DomLt witnessDEM.height witnessPeakL y := by
    intro y hy hdom
    have hm := (witnessDEM.rectMask_eq_true 0 0 0 0 y).mp hy
    change 0 * 2 ≤ witnessDEM.rowOf y ∧ witnessDEM.rowOf y ≤ (0 + 1) * 2 ∧
      0 * 2 ≤ witnessDEM.colOf y ∧ witnessDEM.colOf y ≤ (0 + 1) * 2 at hm
    have hy_eq : witnessDEM.height y ≤ 8 ∧ (witnessDEM.height y = 8 → y = witnessPeakL) := by
      rw [hh_eq]
      split_ifs with h1 h2 h3
      · refine ⟨le_rfl, fun _ ↦ ?_⟩
        rw [← witnessDEM.cell_rowOf_colOf y]
        simp only [witnessPeakL]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · exact ⟨by omega, by omega⟩
      · omega
      · exact ⟨by omega, by omega⟩
    rcases hdom with hlt | ⟨heq, hylt⟩
    · omega
    · exact ne_of_lt hylt (hy_eq.2 (heq.symm.trans hhL)).symm
  have htnL : (buildTileSummary witnessDEM.height (witnessDEM.rectBoundary 0 0 0 0)
      (witnessDEM.rectEdges 0 0 0 0)).treeNode witnessPeakL = true := by
    by_contra hnt
    have hntf : (buildTileSummary witnessDEM.height (witnessDEM.rectBoundary 0 0 0 0)
        (witnessDEM.rectEdges 0 0 0 0)).treeNode witnessPeakL = false :=
      Bool.eq_false_iff.mpr hnt
    have hinL : witnessDEM.rectMask 0 0 0 0 witnessPeakL = true := by
      rw [witnessDEM.rectMask_eq_true, hrL, hcL]
      change 0 * 2 ≤ 1 ∧ 1 ≤ (0 + 1) * 2 ∧ 0 * 2 ≤ 1 ∧ 1 ≤ (0 + 1) * 2
      omega
    obtain ⟨s, hs⟩ := hvalidL.non_treeNode_finalized witnessPeakL hinL hntf
    obtain ⟨y, hy_in, hdom, _⟩ := (hvalidL.finalized_spec witnessPeakL s hs).1
    exact hmaxL y hy_in hdom
  -- Global prominence of `witnessPeakR` is `10` (global maximum).
  have hmaxR : ∀ z : Fin witnessDEM.totalCells, ¬ DomLt witnessDEM.height witnessPeakR z := by
    intro z hdom
    have hz_eq : witnessDEM.height z ≤ 10 ∧ (witnessDEM.height z = 10 → z = witnessPeakR) := by
      rw [hh_eq]
      split_ifs with h1 h2 h3
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · refine ⟨le_rfl, fun _ ↦ ?_⟩
        rw [← witnessDEM.cell_rowOf_colOf z]
        simp only [witnessPeakR]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · exact ⟨by omega, by omega⟩
    rcases hdom with hlt | ⟨heq, hzlt⟩
    · omega
    · exact ne_of_lt hzlt (hz_eq.2 (heq.symm.trans hhR)).symm
  have hpromR : dqProminence witnessDEM witnessPeakR = 10 := by
    rw [dqProminence_exact,
      prominence_eq_height_of_globalMax _ _ _ witnessDEM.globalGraph_connected hmaxR, hhR]
  -- Global prominence of `witnessPeakL` is `8 - 5 = 3` (key col is `5` via `witnessCol`).
  have hadjLC : witnessDEM.globalGraph.Adj witnessPeakL witnessCol := by
    rw [witnessDEM.globalGraph_adj_iff, hrL, hcL, hrC, hcC]
    refine ⟨fun h ↦ ?_, by omega, by omega⟩
    have := congrArg witnessDEM.colOf h
    omega
  have hadjCR : witnessDEM.globalGraph.Adj witnessCol witnessPeakR := by
    rw [witnessDEM.globalGraph_adj_iff, hrC, hcC, hrR, hcR]
    refine ⟨fun h ↦ ?_, by omega, by omega⟩
    have := congrArg witnessDEM.colOf h
    omega
  have hsr5 : SuperlevelReach witnessDEM.globalGraph witnessDEM.height
      (surfaceWeight witnessDEM.height) 5 witnessPeakL witnessPeakR := by
    rw [superlevelReach_iff]
    refine ⟨Walk.cons hadjLC (Walk.cons hadjCR Walk.nil), ?_⟩
    simp only [walkMinWeight_cons, walkMinWeight_nil, surfaceWeight_mk, hhL, hhC, hhR]
    omega
  have hdomLR : DomLt witnessDEM.height witnessPeakL witnessPeakR := Or.inl (by omega)
  have hno6 : ∀ y : Fin witnessDEM.totalCells,
      SuperlevelReach witnessDEM.globalGraph witnessDEM.height
        (surfaceWeight witnessDEM.height) 6 witnessPeakL y →
      y = witnessPeakL := by
    intro y hsr
    rw [superlevelReach_iff_thresholdReachable (heightBounded_surfaceWeight _ _)] at hsr
    obtain ⟨_, _, ⟨q⟩⟩ := hsr
    cases q with
    | nil => rfl
    | @cons a b c hab _ =>
      exfalso
      rw [thresholdGraph_adj_iff, surfaceWeight_mk] at hab
      have := hnb_le5 b hab.1
      omega
  have hkcL : keyCol witnessDEM.globalGraph witnessDEM.height (surfaceWeight witnessDEM.height)
      witnessDEM.globalGraph_connected witnessPeakL = 5 := by
    apply le_antisymm
    · by_contra hgt
      have h6 : 6 ≤ keyCol witnessDEM.globalGraph witnessDEM.height
          (surfaceWeight witnessDEM.height) witnessDEM.globalGraph_connected witnessPeakL := by
        omega
      obtain ⟨y, hdom, hsr⟩ := (le_keyCol_iff _ _ _ witnessDEM.globalGraph_connected
        ⟨witnessPeakR, hdomLR⟩ 6).mp h6
      rw [hno6 y hsr] at hdom
      exact domLt_irrefl _ _ hdom
    · exact (le_keyCol_iff _ _ _ witnessDEM.globalGraph_connected
        ⟨witnessPeakR, hdomLR⟩ 5).mpr ⟨witnessPeakR, hdomLR, hsr5⟩
  have hpromL : dqProminence witnessDEM witnessPeakL = 3 := by
    rw [dqProminence_exact, prominence_eq, hkcL, hhL]
    norm_num
  exact ⟨hpeakL, hnbL, htnL, hpromL, hpromR⟩

/-! ### Adversarial Tile Family with `k ^ 2` Strictly Interior Outside Peaks (`|Out| = Ω(n²)`) -/

/-- Adversarial `(2k + 1) × (2k + 1)` single-tile DEM (`n = 2k + 1`) with `k` parallel mountain
corridors along odd rows separated by height-`0` moats along even rows. Within each odd row
`2t + 1` (`0 ≤ t < k`):
- Boundary cell `(2t + 1, 0)` has height `2k`.
- Interior peak `(2t + 1, 2j + 1)` (`0 ≤ j < k`) has height `2k + 1 + j` (strictly increasing).
- Interior col `(2t + 1, 2j + 2)` (`0 ≤ j < k - 1`) has height `2k - 1 - j` (strictly decreasing).
- Right boundary cell `(2t + 1, 2k)` has height `0`.

Every single one of the `k ^ 2` strictly interior peaks `(2t + 1, 2j + 1)` reaches the left tile
boundary `(2t + 1, 0)` at height `2k - j`, strictly higher than any path to any higher vertex
(which must cross a col of height `≤ 2k - 1 - j` or an even-row moat of height `0`). -/
def adversarialTileDEM (k : ℕ) (hk : 0 < k) : TiledDEM where
  numRows := 1
  numCols := 1
  tileH := 2 * k
  tileW := 2 * k
  hR := Nat.one_pos
  hC := Nat.one_pos
  hH := by omega
  hW := by omega
  height := fun x ↦
    let p := finProdFinEquiv.symm x
    let r := p.1.val
    let c := p.2.val
    if r % 2 = 0 then 0
    else if c = 0 then (2 * k : ℤ)
    else if c = 2 * k then 0
    else if c % 2 = 1 then (2 * k : ℤ) + 1 + (c / 2 : ℕ)
    else (2 * k : ℤ) - (c / 2 : ℕ)

/-- Sharpness witness backing `README.md` (`## Formalization Notes` on Section IV.B, line 158):
On the `(2k + 1) × (2k + 1)` 8-neighbor king-grid tile `adversarialTileDEM k hk`, all `k ^ 2`
interior cells `(2t + 1, 2j + 1)` (`t, j < k`) are genuine strict local peaks, lie strictly off the
tile boundary, and are retained as outside peaks (`treeNode = true`) by the water sweep. In
particular, for every `k ≥ 3`, the number of strictly interior outside peaks exceeds the tile side
length `n = 2k + 1` (`k ^ 2 > 2k + 1`), confirming that `< n` is an empirical property on natural
terrain rather than a worst-case bound. -/
theorem adversarialTile_outside_peaks_card_ge (k : ℕ) (hk : 0 < k) :
    let d := adversarialTileDEM k hk
    let sum := buildTileSummary d.height (d.rectBoundary 0 0 0 0) (d.rectEdges 0 0 0 0)
    ∃ S : Finset (Fin d.totalCells), k * k ≤ S.card ∧
      ∀ x ∈ S, IsPeak d.globalGraph d.height x ∧
        d.rectBoundary 0 0 0 0 x = false ∧
        sum.treeNode x = true := by
  intro d sum
  have htr : d.totalRows = 2 * k + 1 := by
    change 1 * (2 * k) + 1 = 2 * k + 1
    omega
  have htc : d.totalCols = 2 * k + 1 := by
    change 1 * (2 * k) + 1 = 2 * k + 1
    omega
  have hmask_all : ∀ x : Fin d.totalCells, d.rectMask 0 0 0 0 x = true := by
    intro x
    rw [TiledDEM.rectMask_eq_true]
    have hr := d.rowOf_lt x
    have hc := d.colOf_lt x
    rw [htr] at hr
    rw [htc] at hc
    change 0 * (2 * k) ≤ d.rowOf x ∧ d.rowOf x ≤ (0 + 1) * (2 * k) ∧
      0 * (2 * k) ≤ d.colOf x ∧ d.colOf x ≤ (0 + 1) * (2 * k)
    omega
  have hedges_all : ∀ e, e ∈ d.rectEdges 0 0 0 0 ↔
      e ∈ graphEdges d.globalGraph (surfaceWeight d.height) := by
    intro e; simp [TiledDEM.mem_rectEdges, hmask_all]
  have hvalid := (validSummary_buildTileSummary
    (d.rect_validRegion (r₁ := 0) (r₂ := 0) (c₁ := 0) (c₂ := 0)
      le_rfl Nat.one_pos le_rfl Nat.one_pos)).congr hmask_all hedges_all
  have hG_all :
      toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height)) = d.globalGraph :=
    toSimpleGraph_graphEdges d.globalGraph (surfaceWeight d.height)
  have hw_eq : ∀ ⦃a b : Fin d.totalCells⦄,
      (toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height))).Adj a b →
      maxEdgeWeight (graphEdges d.globalGraph (surfaceWeight d.height)) s(a, b) =
        surfaceWeight d.height s(a, b) := fun a b hab ↦
    maxEdgeWeight_graphEdges d.globalGraph (surfaceWeight d.height) (hG_all ▸ hab)
  -- Helper evaluation formula for `d.height` in terms of `rowOf` and `colOf`.
  have hheight_eq : ∀ x : Fin d.totalCells,
      d.height x =
        if d.rowOf x % 2 = 0 then 0
        else if d.colOf x = 0 then (2 * k : ℤ)
        else if d.colOf x = 2 * k then 0
        else if d.colOf x % 2 = 1 then (2 * k : ℤ) + 1 + (d.colOf x / 2 : ℕ)
        else (2 * k : ℤ) - (d.colOf x / 2 : ℕ) := fun x ↦ by
    simp only [TiledDEM.rowOf_eq_fst, TiledDEM.colOf_eq_snd]
    rfl
  -- Map `(t, j) : Fin k × Fin k` to the strictly interior peak `(2t + 1, 2j + 1)`.
  let pk : Fin k × Fin k → Fin d.totalCells := fun tj ↦
    d.cell ⟨2 * tj.1.val + 1, by rw [htr]; omega⟩ ⟨2 * tj.2.val + 1, by rw [htc]; omega⟩
  have hpk_inj : Function.Injective pk := by
    intro ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ heq
    have hr := congrArg d.rowOf heq
    have hc := congrArg d.colOf heq
    simp only [pk, TiledDEM.rowOf_cell, TiledDEM.colOf_cell] at hr hc
    change 2 * t₁.val + 1 = 2 * t₂.val + 1 at hr
    change 2 * j₁.val + 1 = 2 * j₂.val + 1 at hc
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  -- Every `pk (t, j)` satisfies all three predicates!
  have hpk_mem : ∀ tj : Fin k × Fin k,
      IsPeak d.globalGraph d.height (pk tj) ∧
        d.rectBoundary 0 0 0 0 (pk tj) = false ∧
        sum.treeNode (pk tj) = true := by
    intro ⟨t, j⟩
    have hr_pk : d.rowOf (pk (t, j)) = 2 * t.val + 1 := by simp [pk]
    have hc_pk : d.colOf (pk (t, j)) = 2 * j.val + 1 := by simp [pk]
    have hh_pk : d.height (pk (t, j)) = (2 * k : ℤ) + 1 + (j.val : ℤ) := by
      rw [hheight_eq, hr_pk, hc_pk]
      have h1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
      have h2 : 2 * j.val + 1 ≠ 0 := by omega
      have h3 : 2 * j.val + 1 ≠ 2 * k := by omega
      have h4 : (2 * j.val + 1) % 2 = 1 := by omega
      have h5 : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
    -- (1) Genuine strict local peak: every 8-neighbor has height `≤ 2k < 2k + 1 + j`.
    have his_peak : IsPeak d.globalGraph d.height (pk (t, j)) := by
      rw [isPeak_iff]
      intro v hadj
      rw [d.globalGraph_adj_iff, hr_pk, hc_pk] at hadj
      rw [hheight_eq, hh_pk]
      by_cases hre : d.rowOf v % 2 = 0
      · simp [hre]; omega
      · have hrv : d.rowOf v = 2 * t.val + 1 := by omega
        have hcv_ne : d.colOf v ≠ 2 * j.val + 1 := by
          intro hcv
          apply hadj.1
          rw [← d.cell_rowOf_colOf v]
          simp only [pk]
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        have hcv_even : d.colOf v % 2 = 0 := by omega
        simp only [hre, ↓reduceIte]
        split_ifs <;> omega
    -- (2) Strictly interior (not on tile boundary).
    have hnb : d.rectBoundary 0 0 0 0 (pk (t, j)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      have hbd := ((d.rectBoundary_eq_true 0 0 0 0 (pk (t, j))).mp hb).2
      rw [hr_pk, hc_pk] at hbd
      change 2 * t.val + 1 = 0 * (2 * k) ∨ 2 * t.val + 1 = (0 + 1) * (2 * k) ∨
        2 * j.val + 1 = 0 * (2 * k) ∨ 2 * j.val + 1 = (0 + 1) * (2 * k) at hbd
      omega
    -- (3) Outside peak (`sum.treeNode (pk (t, j)) = true`):
    -- Walk left along odd row `2t + 1` to boundary `(2t + 1, 0)` staying at height `≥ 2k - j`.
    let bCell : Fin d.totalCells :=
      d.cell ⟨2 * t.val + 1, by rw [htr]; omega⟩ ⟨0, by rw [htc]; omega⟩
    have hb_bd : d.rectBoundary 0 0 0 0 bCell = true := by
      rw [TiledDEM.rectBoundary_eq_true]
      exact ⟨hmask_all bCell, Or.inr (Or.inr (Or.inl (by simp [bCell])))⟩
    let thresh : ℤ := (2 * k : ℤ) - (j.val : ℤ)
    have hthresh_pos : 0 < thresh := by omega
    have hsr_bd : SuperlevelReach d.globalGraph d.height (surfaceWeight d.height)
        thresh (pk (t, j)) bCell := by
      -- Walk horizontally from column `c` down to column `0` along row `2t + 1`.
      have hwalk : ∀ (c : ℕ) (hc_le : c ≤ 2 * j.val + 1),
          SuperlevelReach d.globalGraph d.height (surfaceWeight d.height) thresh
            (d.cell ⟨2 * t.val + 1, by rw [htr]; omega⟩ ⟨c, by rw [htc]; omega⟩) bCell := by
        intro c
        induction c with
        | zero =>
          intro _
          refine superlevelReach_refl _ _ _ ?_
          rw [hheight_eq]
          have h1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
          simp only [TiledDEM.rowOf_cell, TiledDEM.colOf_cell, h1, ↓reduceIte]
          omega
        | succ c ih =>
          intro hc_le
          let u₁ := d.cell ⟨2 * t.val + 1, by rw [htr]; omega⟩ ⟨c + 1, by rw [htc]; omega⟩
          let u₀ := d.cell ⟨2 * t.val + 1, by rw [htr]; omega⟩ ⟨c, by rw [htc]; omega⟩
          have hadj : d.globalGraph.Adj u₁ u₀ := by
            rw [d.globalGraph_adj_iff]
            refine ⟨fun h ↦ ?_, ⟨by simp [u₁, u₀], by simp [u₁, u₀]⟩,
              ⟨by simp [u₁, u₀], by simp [u₁, u₀]; omega⟩⟩
            have := congrArg d.colOf h
            simp [u₁, u₀] at this
          have hge : ∀ (c' : ℕ) (hc' : c' ≤ 2 * j.val + 1),
              thresh ≤ d.height (d.cell ⟨2 * t.val + 1, by rw [htr]; omega⟩
                ⟨c', by rw [htc]; omega⟩) := by
            intro c' hc'
            rw [hheight_eq]
            simp only [TiledDEM.rowOf_cell, TiledDEM.colOf_cell]
            have h1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
            have h3 : c' ≠ 2 * k := by omega
            simp only [h1, h3, ↓reduceIte]
            split_ifs <;> omega
          have hstep : SuperlevelReach d.globalGraph d.height (surfaceWeight d.height)
              thresh u₁ u₀ := by
            rw [superlevelReach_iff]
            refine ⟨Walk.cons hadj Walk.nil, ?_⟩
            simp only [walkMinWeight_cons, walkMinWeight_nil, surfaceWeight_mk, le_min_iff]
            exact ⟨⟨hge (c + 1) hc_le, hge c (by omega)⟩, hge c (by omega)⟩
          exact hstep.trans (heightBounded_surfaceWeight _ _) (ih (by omega))
      exact hwalk (2 * j.val + 1) le_rfl
    -- At threshold `thresh = 2k - j`, any cell reachable from `pk (t, j)` stays in row `2t + 1`
    -- with column `≤ 2j + 1`, hence has height `≤ 2k + 1 + j` and cannot dominate `pk (t, j)`!
    have hno_dom : ∀ y : Fin d.totalCells,
        SuperlevelReach d.globalGraph d.height (surfaceWeight d.height) thresh (pk (t, j)) y →
        ¬ DomLt d.height (pk (t, j)) y := by
      intro y hsr
      rw [superlevelReach_iff_thresholdReachable (heightBounded_surfaceWeight _ _)] at hsr
      obtain ⟨_, _, ⟨q⟩⟩ := hsr
      have hstay : ∀ {a b : Fin d.totalCells},
          (thresholdGraph d.globalGraph (surfaceWeight d.height) thresh).Walk a b →
          d.rowOf a = 2 * t.val + 1 ∧ d.colOf a ≤ 2 * j.val + 1 →
          d.rowOf b = 2 * t.val + 1 ∧ d.colOf b ≤ 2 * j.val + 1 := by
        intro a b w ha
        induction w with
        | nil => exact ha
        | @cons x z w' hxz _ ih =>
          rw [thresholdGraph_adj_iff, surfaceWeight_mk, le_min_iff] at hxz
          have hstep := (d.globalGraph_adj_iff x z).mp hxz.1
          have hrz : d.rowOf z = 2 * t.val + 1 := by
            by_contra hne
            have heven : d.rowOf z % 2 = 0 := by omega
            have hh0 : d.height z = 0 := by rw [hheight_eq]; simp [heven]
            omega
          have hcz : d.colOf z ≤ 2 * j.val + 1 := by
            by_contra hgt
            have hcol_eq : d.colOf z = 2 * j.val + 2 := by omega
            have hlt_t : d.height z < thresh := by
              rw [hheight_eq, hrz, hcol_eq]
              have h1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
              have h2 : 2 * j.val + 2 ≠ 0 := by omega
              have h4 : (2 * j.val + 2) % 2 ≠ 1 := by omega
              have h5 : (2 * j.val + 2) / 2 = j.val + 1 := by omega
              simp only [h1, h2, h4, h5, ↓reduceIte]
              split_ifs <;> omega
            omega
          exact ih ⟨hrz, hcz⟩
      have hy_stay := hstay q ⟨hr_pk, by omega⟩
      intro hdom
      have hy_lt : y = pk (t, j) ∨ d.height y < d.height (pk (t, j)) := by
        by_cases hce : d.colOf y = 2 * j.val + 1
        · left
          rw [← d.cell_rowOf_colOf y]
          simp only [pk]
          congr 1 <;> exact Fin.ext (by dsimp; omega)
        · right
          rw [hheight_eq, hy_stay.1, hh_pk]
          have h1 : (2 * t.val + 1) % 2 ≠ 0 := by omega
          have h3 : d.colOf y ≠ 2 * k := by omega
          simp only [h1, h3, ↓reduceIte]
          split_ifs <;> omega
      rcases hy_lt with rfl | hlt
      · exact domLt_irrefl _ _ hdom
      · rcases hdom with h | ⟨h, _⟩ <;> omega
    have htn : sum.treeNode (pk (t, j)) = true := by
      by_contra hnt
      obtain ⟨s, hs⟩ := hvalid.non_treeNode_finalized (pk (t, j)) rfl (Bool.eq_false_iff.mpr hnt)
      have hspec := hvalid.finalized_spec (pk (t, j)) s hs
      obtain ⟨y, _, hdom, hsr_y⟩ := hspec.1
      have hsr_y' : SuperlevelReach d.globalGraph d.height (surfaceWeight d.height)
          s (pk (t, j)) y := by
        rwa [← superlevelReach_congr hG_all d.height hw_eq]
      have hs_lt : s < thresh := by
        by_contra hge
        exact hno_dom y (hsr_y'.mono (not_lt.mp hge)) hdom
      have hsr_bd' :
          SuperlevelReach (toSimpleGraph (graphEdges d.globalGraph (surfaceWeight d.height)))
            d.height (maxEdgeWeight (graphEdges d.globalGraph (surfaceWeight d.height)))
            thresh (pk (t, j)) bCell :=
        (superlevelReach_congr hG_all d.height hw_eq thresh (pk (t, j)) bCell).mpr hsr_bd
      exact hspec.2.2 thresh hs_lt bCell hb_bd hsr_bd'
    exact ⟨his_peak, hnb, htn⟩
  refine ⟨(Finset.univ : Finset (Fin k × Fin k)).image pk, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpk_inj]
    simp
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨tj, _, rfl⟩ := hx
    exact hpk_mem tj

end Papers.arxiv_2607_26496
