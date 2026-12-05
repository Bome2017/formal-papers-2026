module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Low-Pathwidth GRAND:
   Exact Likelihood-Ordered Enumeration for BPSK Transmission over Correlated Gaussian Noise",
   arXiv:2607.28363, https://arxiv.org/abs/2607.28363v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Papers.arxiv_2607_28363.ModelMetric

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Bounded-Pathwidth Graphical Enumeration and Separator Accounting

Formalizes the bounded-pathwidth graphical representation and likelihood-ordered enumeration theory
of `arXiv:2607.28363v1` on canonical `SimpleGraph.IsPathDecomposition`,
`SimpleGraph.IsPathDecompositionOfWidthLe`, and `SimpleGraph.pathwidth` carriers under standard
Lean axioms:

1. **Interval characterization and first-bag indices**: equivalence between linear bag
   interpolation (`SimpleGraph.IsPathDecomposition`) and nonempty vertex-bag intervals
   `Set.Icc (firstVertexBag hX v) (lastVertexBag hX v)`, together with minimum edge-bag assignment
   indices `firstEdgeBag`.
2. **Active frontiers and Kinnersley's characterization**: active frontiers, induced frontier bags,
   last-neighbor interval endpoints, frontier width, path decompositions induced by vertex
   orderings, and Kinnersley's equality equating `G.pathwidth` to the minimum frontier width over
   all vertex permutations `Equiv.Perm (Fin n)`.
3. **Exact path-decomposition representation**: general binary pairwise graph energies, exact
   specialization to the Gaussian pseudo-Boolean metric `quadMetric` on `precisionGraph Q`,
   bag-assignment states, local bag costs, consistent source-to-sink paths `PathDecompPath`,
   bijective correspondence with binary assignments `V → ZMod 2`, exact path-cost and full-space
   partition-function identities, and metric-ordered enumeration preservation.
4. **Banded path decompositions and state/transition accounting**: banded bags and separators for
   bounded half-bandwidth precision matrices, bijection between compatible consecutive bag-state
   pairs and union-bag states, transition upper bound `2 ^ (2 * (w + 1))`, separator-restriction
   grouping, and the exact degree-`2` outgoing transition count for banded bags.
5. **Non-vacuity witnesses**: explicit non-banded permuted chain precision matrix witnessing strict
   gap between coordinate frontier width and pathwidth alongside `benchmarkPrecision`.

## Main declarations
- `isPathDecomposition_iff_interval`, `firstVertexBag`, `lastVertexBag`, `mem_bag_iff_mem_Icc`,
  `exists_mem_bag_of_mem_edgeSet`, `firstEdgeBag`, `firstEdgeBag_mk_eq_max`
- `activeFrontier`, `frontierBag`, `lastNeighborIndex`, `mem_frontierBag_iff`, `frontierWidth`,
  `isPathDecomposition_frontierBag`, `isPathDecompositionOfWidthLe_frontierBag`,
  `exists_perm_frontierWidth_eq_pathwidth`, `pathwidth_eq_inf_frontierWidth`
- `pairwiseGraphEnergy`, `quadMetric_eq_pairwiseGraphEnergy`, `BagState`, `bagRestrict`,
  `bagExtendZero`, `bagLocalCost`, `BagCompatible`, `PathDecompPath`, `pathDecompPathCost`,
  `pathDecompPathEquiv`, `pathDecompPathCost_eq_pairwiseGraphEnergy`,
  `sum_exp_neg_pairwiseGraphEnergy_eq`, `bijective_and_monotone_of_pathDecomp_enum`,
  `lpGrand_ordering_of_pathDecomp_enum`
- `bandedBag`, `isPathDecompositionOfWidthLe_bandedBag`,
  `pathwidth_precisionGraph_le_of_hasHalfBandwidth`, `bandedSeparator`, `compatiblePairEquiv`,
  `card_compatiblePairs`, `card_compatiblePairs_le_of_card_le`,
  `bagCompatible_iff_restrict_inter_eq`, `card_outgoing_bandedBag_eq_two`
- `permutedChainPrecision`, `nonbanded_pathwidth_witness`, `benchmarkPrecision_pathwidth_witness`

## Source correspondence
- Path decomposition definition and interval property (`arXiv:2607.28363v1`):
  `def:path_decomposition`
- Active frontier, frontier bags, last-neighbor interval, frontier width, and Kinnersley's
  characterization: `eq:active_frontier`, `eq:frontier_bag`, `eq:induced_frontier_width`
- General binary pairwise energy, layered bag-assignment DAG, local costs, consistency, and exact
  path-decomposition representation: `thm:pathwidth`, `eq:general_pairwise_energy`,
  `app:proof_thm_pathwidth`, `eq:bag_local_cost`, `eq:bag_consistency`, `eq:order`
- Banded path decomposition and state/transition accounting: `rem:pathwidth_accounting`
- Non-banded permuted chain validation witness: `ssec:nonbanded_validation`

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2607_28363

open scoped BigOperators Matrix

section IntervalCharacterization

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Fin m → Set V}

/-- Every edge `e ∈ G.edgeSet` has at least one bag in a path decomposition containing all of its
endpoints. -/
theorem exists_mem_bag_of_mem_edgeSet (hX : G.IsPathDecomposition X) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ t : Fin m, ∀ v ∈ e, v ∈ X t := by
  induction e using Sym2.ind with
  | _ u w =>
    obtain ⟨t, hu, hw⟩ := hX.exists_bag_of_adj ((SimpleGraph.mem_edgeSet G).mp he)
    refine ⟨t, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

/-- Minimum bag index `τ(v) = min {t | v ∈ X t}` containing vertex `v` in a path decomposition. -/
noncomputable def firstVertexBag (hX : G.IsPathDecomposition X) (v : V) : Fin m :=
  ((Set.toFinite {t : Fin m | v ∈ X t}).toFinset).min'
    ⟨(hX.exists_mem_of_vertex v).choose,
      (Set.toFinite {t : Fin m | v ∈ X t}).mem_toFinset.mpr
        (hX.exists_mem_of_vertex v).choose_spec⟩

/-- Definitional unfolding lemma for `firstVertexBag`. -/
theorem firstVertexBag_def (hX : G.IsPathDecomposition X) (v : V) :
    firstVertexBag hX v =
      ((Set.toFinite {t : Fin m | v ∈ X t}).toFinset).min'
        ⟨(hX.exists_mem_of_vertex v).choose,
          (Set.toFinite {t : Fin m | v ∈ X t}).mem_toFinset.mpr
            (hX.exists_mem_of_vertex v).choose_spec⟩ := by rfl

/-- Maximum bag index `max {t | v ∈ X t}` containing vertex `v` in a path decomposition. -/
noncomputable def lastVertexBag (hX : G.IsPathDecomposition X) (v : V) : Fin m :=
  ((Set.toFinite {t : Fin m | v ∈ X t}).toFinset).max'
    ⟨(hX.exists_mem_of_vertex v).choose,
      (Set.toFinite {t : Fin m | v ∈ X t}).mem_toFinset.mpr
        (hX.exists_mem_of_vertex v).choose_spec⟩

/-- Definitional unfolding lemma for `lastVertexBag`. -/
theorem lastVertexBag_def (hX : G.IsPathDecomposition X) (v : V) :
    lastVertexBag hX v =
      ((Set.toFinite {t : Fin m | v ∈ X t}).toFinset).max'
        ⟨(hX.exists_mem_of_vertex v).choose,
          (Set.toFinite {t : Fin m | v ∈ X t}).mem_toFinset.mpr
            (hX.exists_mem_of_vertex v).choose_spec⟩ := by rfl

/-- Every vertex belongs to its first assigned bag `X (firstVertexBag hX v)`. -/
@[simp]
theorem mem_bag_firstVertexBag (hX : G.IsPathDecomposition X) (v : V) :
    v ∈ X (firstVertexBag hX v) := by
  let hs := Set.toFinite {t : Fin m | v ∈ X t}
  have hmem := Finset.min'_mem hs.toFinset ⟨(hX.exists_mem_of_vertex v).choose,
    hs.mem_toFinset.mpr (hX.exists_mem_of_vertex v).choose_spec⟩
  exact hs.mem_toFinset.mp hmem

/-- Every vertex belongs to its last assigned bag `X (lastVertexBag hX v)`. -/
@[simp]
theorem mem_bag_lastVertexBag (hX : G.IsPathDecomposition X) (v : V) :
    v ∈ X (lastVertexBag hX v) := by
  let hs := Set.toFinite {t : Fin m | v ∈ X t}
  have hmem := Finset.max'_mem hs.toFinset ⟨(hX.exists_mem_of_vertex v).choose,
    hs.mem_toFinset.mpr (hX.exists_mem_of_vertex v).choose_spec⟩
  exact hs.mem_toFinset.mp hmem

/-- Minimality of `firstVertexBag`: if `v ∈ X t`, then `firstVertexBag hX v ≤ t`. -/
theorem firstVertexBag_le (hX : G.IsPathDecomposition X) {v : V} {t : Fin m} (hv : v ∈ X t) :
    firstVertexBag hX v ≤ t :=
  Finset.min'_le _ t ((Set.toFinite {s : Fin m | v ∈ X s}).mem_toFinset.mpr hv)

/-- Maximality of `lastVertexBag`: if `v ∈ X t`, then `t ≤ lastVertexBag hX v`. -/
theorem le_lastVertexBag (hX : G.IsPathDecomposition X) {v : V} {t : Fin m} (hv : v ∈ X t) :
    t ≤ lastVertexBag hX v :=
  Finset.le_max' _ t ((Set.toFinite {s : Fin m | v ∈ X s}).mem_toFinset.mpr hv)

/-- For every vertex `v`, `firstVertexBag hX v ≤ lastVertexBag hX v`. -/
theorem firstVertexBag_le_lastVertexBag (hX : G.IsPathDecomposition X) (v : V) :
    firstVertexBag hX v ≤ lastVertexBag hX v :=
  firstVertexBag_le hX (mem_bag_lastVertexBag hX v)

/-- Characterization of `firstVertexBag` as the unique earliest bag containing `v`. -/
theorem firstVertexBag_eq_iff (hX : G.IsPathDecomposition X) (v : V) (t : Fin m) :
    firstVertexBag hX v = t ↔ v ∈ X t ∧ ∀ s : Fin m, v ∈ X s → t ≤ s := by
  refine ⟨?_, fun ⟨hvt, hmin⟩ ↦ le_antisymm (firstVertexBag_le hX hvt)
    (hmin _ (mem_bag_firstVertexBag hX v))⟩
  rintro rfl
  exact ⟨mem_bag_firstVertexBag hX v, fun s hs ↦ firstVertexBag_le hX hs⟩

/-- Interval membership characterization: in a path decomposition, `v ∈ X t` if and only if `t`
lies in `[firstVertexBag hX v, lastVertexBag hX v]`. -/
theorem mem_bag_iff_mem_Icc (hX : G.IsPathDecomposition X) (v : V) (t : Fin m) :
    v ∈ X t ↔ firstVertexBag hX v ≤ t ∧ t ≤ lastVertexBag hX v := by
  refine ⟨fun hv ↦ ⟨firstVertexBag_le hX hv, le_lastVertexBag hX hv⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  exact hX.inter_subset_of_le h1 h2 ⟨mem_bag_firstVertexBag hX v, mem_bag_lastVertexBag hX v⟩

/-- The set of bag indices containing `v` equals
`Set.Icc (firstVertexBag hX v) (lastVertexBag hX v)`. -/
theorem setOf_mem_bag_eq_Icc (hX : G.IsPathDecomposition X) (v : V) :
    {t : Fin m | v ∈ X t} = Set.Icc (firstVertexBag hX v) (lastVertexBag hX v) := by
  ext t; exact mem_bag_iff_mem_Icc hX v t

/-- Equivalence between `SimpleGraph.IsPathDecomposition` (linear bag interpolation) and the
interval formulation requiring `{t | v ∈ X t}` to be a nonempty closed interval `Set.Icc a b` for
every vertex `v`. -/
theorem isPathDecomposition_iff_interval (G : SimpleGraph V) {m : ℕ} (X : Fin m → Set V) :
    G.IsPathDecomposition X ↔
      1 ≤ m ∧ (⋃ t, X t) = Set.univ ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∃ t : Fin m, u ∈ X t ∧ v ∈ X t) ∧
        (∀ v : V, ∃ a b : Fin m, a ≤ b ∧ {t : Fin m | v ∈ X t} = Set.Icc a b) := by
  rw [SimpleGraph.isPathDecomposition_iff]
  refine ⟨fun ⟨hm, hcov, hadj, hint⟩ ↦ ?_, fun ⟨hm, hcov, hadj, hIcc⟩ ↦ ?_⟩
  · have hX : G.IsPathDecomposition X := ⟨hm, hcov, hadj, hint⟩
    exact ⟨hm, hcov, hadj, fun v ↦ ⟨firstVertexBag hX v, lastVertexBag hX v,
      firstVertexBag_le_lastVertexBag hX v, setOf_mem_bag_eq_Icc hX v⟩⟩
  · refine ⟨hm, hcov, hadj, fun i j l hij hjl v ⟨hvi, hvl⟩ ↦ ?_⟩
    obtain ⟨a, b, _, hEq⟩ := hIcc v
    have hi : i ∈ Set.Icc a b := (Set.ext_iff.mp hEq i).mp hvi
    have hl : l ∈ Set.Icc a b := (Set.ext_iff.mp hEq l).mp hvl
    exact (Set.ext_iff.mp hEq j).mpr ⟨hi.1.trans hij, hjl.trans hl.2⟩

/-- Minimum bag index `τ(e) = min {t | ∀ v ∈ e, v ∈ X t}` containing both endpoints of an edge
`e ∈ G.edgeSet` in a path decomposition. -/
noncomputable def firstEdgeBag (hX : G.IsPathDecomposition X) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : Fin m :=
  ((Set.toFinite {t : Fin m | ∀ v ∈ e, v ∈ X t}).toFinset).min'
    ⟨(exists_mem_bag_of_mem_edgeSet hX he).choose,
      (Set.toFinite {t : Fin m | ∀ v ∈ e, v ∈ X t}).mem_toFinset.mpr
        (exists_mem_bag_of_mem_edgeSet hX he).choose_spec⟩

/-- Definitional unfolding lemma for `firstEdgeBag`. -/
theorem firstEdgeBag_def (hX : G.IsPathDecomposition X) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    firstEdgeBag hX he =
      ((Set.toFinite {t : Fin m | ∀ v ∈ e, v ∈ X t}).toFinset).min'
        ⟨(exists_mem_bag_of_mem_edgeSet hX he).choose,
          (Set.toFinite {t : Fin m | ∀ v ∈ e, v ∈ X t}).mem_toFinset.mpr
            (exists_mem_bag_of_mem_edgeSet hX he).choose_spec⟩ := by rfl

/-- Every endpoint `v ∈ e` of an edge `e ∈ G.edgeSet` belongs to `X (firstEdgeBag hX he)`. -/
theorem mem_bag_firstEdgeBag (hX : G.IsPathDecomposition X) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {v : V} (hv : v ∈ e) : v ∈ X (firstEdgeBag hX he) := by
  let hs := Set.toFinite {t : Fin m | ∀ u ∈ e, u ∈ X t}
  have hmem := Finset.min'_mem hs.toFinset ⟨(exists_mem_bag_of_mem_edgeSet hX he).choose,
    hs.mem_toFinset.mpr (exists_mem_bag_of_mem_edgeSet hX he).choose_spec⟩
  exact (hs.mem_toFinset.mp hmem) v hv

/-- Minimality of `firstEdgeBag`: if `t` contains all endpoints of `e`, then
`firstEdgeBag hX he ≤ t`. -/
theorem firstEdgeBag_le (hX : G.IsPathDecomposition X) {e : Sym2 V} (he : e ∈ G.edgeSet)
    {t : Fin m} (ht : ∀ v ∈ e, v ∈ X t) : firstEdgeBag hX he ≤ t :=
  Finset.min'_le _ t ((Set.toFinite {s : Fin m | ∀ v ∈ e, v ∈ X s}).mem_toFinset.mpr ht)

/-- Characterization of `firstEdgeBag` as the unique earliest bag containing all endpoints of `e`.
-/
theorem firstEdgeBag_eq_iff (hX : G.IsPathDecomposition X) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (t : Fin m) :
    firstEdgeBag hX he = t ↔
      (∀ v ∈ e, v ∈ X t) ∧ ∀ s : Fin m, (∀ v ∈ e, v ∈ X s) → t ≤ s := by
  refine ⟨?_, fun ⟨ht, hmin⟩ ↦ le_antisymm (firstEdgeBag_le hX he ht)
    (hmin _ fun v hv ↦ mem_bag_firstEdgeBag hX he hv)⟩
  rintro rfl
  exact ⟨fun v hv ↦ mem_bag_firstEdgeBag hX he hv, fun s hs ↦ firstEdgeBag_le hX he hs⟩

/-- For an edge `s(u, v) ∈ G.edgeSet`, its first containing bag index equals
`max (firstVertexBag hX u) (firstVertexBag hX v)`. -/
theorem firstEdgeBag_mk_eq_max (hX : G.IsPathDecomposition X) {u v : V}
    (he : s(u, v) ∈ G.edgeSet) :
    firstEdgeBag hX he = max (firstVertexBag hX u) (firstVertexBag hX v) := by
  rw [firstEdgeBag_eq_iff]
  obtain ⟨w, hwu, hwv⟩ := hX.exists_bag_of_adj ((SimpleGraph.mem_edgeSet G).mp he)
  have hmax : max (firstVertexBag hX u) (firstVertexBag hX v) ≤ w :=
    max_le (firstVertexBag_le hX hwu) (firstVertexBag_le hX hwv)
  refine ⟨fun x hx ↦ ?_, fun s hs ↦ ?_⟩
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact (mem_bag_iff_mem_Icc hX x _).mpr ⟨le_max_left _ _, hmax.trans (le_lastVertexBag hX hwu)⟩
    · exact (mem_bag_iff_mem_Icc hX x _).mpr
        ⟨le_max_right _ _, hmax.trans (le_lastVertexBag hX hwv)⟩
  · exact max_le (firstVertexBag_le hX (hs u (Sym2.mem_mk_left u v)))
      (firstVertexBag_le hX (hs v (Sym2.mem_mk_right u v)))

end IntervalCharacterization

section ActiveFrontierAndKinnersley

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (π : Equiv.Perm (Fin n))

/-- Active frontier `ℱ_t(π)` immediately before processing `π t` under vertex ordering `π`:
vertices `π i` with `i < t` adjacent in `G` to at least one `π j` with `t ≤ j`. -/
def activeFrontier (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦
    ∃ i : Fin n, i < t ∧ π i = v ∧ ∃ j : Fin n, t ≤ j ∧ G.Adj (π i) (π j)

/-- Definitional unfolding lemma for `activeFrontier`. -/
theorem activeFrontier_def (t : Fin n) :
    activeFrontier G π t =
      Finset.univ.filter fun v : Fin n ↦
        ∃ i : Fin n, i < t ∧ π i = v ∧ ∃ j : Fin n, t ≤ j ∧ G.Adj (π i) (π j) := by rfl

@[simp]
theorem mem_activeFrontier_iff (t v : Fin n) :
    v ∈ activeFrontier G π t ↔
      ∃ i : Fin n, i < t ∧ π i = v ∧ ∃ j : Fin n, t ≤ j ∧ G.Adj (π i) (π j) := by
  simp [activeFrontier_def]

/-- Membership of an ordered vertex `π i` in `activeFrontier G π t`. -/
theorem apply_mem_activeFrontier_iff (i t : Fin n) :
    π i ∈ activeFrontier G π t ↔ i < t ∧ ∃ j : Fin n, t ≤ j ∧ G.Adj (π i) (π j) := by
  rw [mem_activeFrontier_iff]
  refine ⟨fun ⟨i', hi', heq, hj⟩ ↦ ?_, fun ⟨hit, hj⟩ ↦ ⟨i, hit, rfl, hj⟩⟩
  obtain rfl : i' = i := π.injective heq
  exact ⟨hi', hj⟩

/-- The current vertex `π t` never belongs to `activeFrontier G π t`. -/
theorem apply_notMem_activeFrontier (t : Fin n) : π t ∉ activeFrontier G π t := by
  rw [apply_mem_activeFrontier_iff]
  exact fun ⟨hlt, _⟩ ↦ lt_irrefl t hlt

/-- Frontier bag `ℬ_t = ℱ_t(π) ∪ {π t}` associated with vertex ordering `π` at step `t`. -/
def frontierBag (t : Fin n) : Finset (Fin n) :=
  insert (π t) (activeFrontier G π t)

/-- Definitional unfolding lemma for `frontierBag`. -/
theorem frontierBag_def (t : Fin n) :
    frontierBag G π t = insert (π t) (activeFrontier G π t) := by rfl

@[simp]
theorem mem_frontierBag (t v : Fin n) :
    v ∈ frontierBag G π t ↔ v = π t ∨ v ∈ activeFrontier G π t := by
  rw [frontierBag_def, Finset.mem_insert]

theorem apply_mem_frontierBag_self (t : Fin n) : π t ∈ frontierBag G π t := by
  rw [mem_frontierBag]; exact Or.inl rfl

/-- Because `π t ∉ activeFrontier G π t`, `(frontierBag G π t).card` equals
`(activeFrontier G π t).card + 1`. -/
@[simp]
theorem card_frontierBag (t : Fin n) :
    (frontierBag G π t).card = (activeFrontier G π t).card + 1 := by
  rw [frontierBag_def, Finset.card_insert_of_notMem (apply_notMem_activeFrontier G π t)]

/-- Last-neighbor index `ℓ_i = max ({i} ∪ {j | i < j ∧ G.Adj (π i) (π j)})` under ordering `π`. -/
def lastNeighborIndex (i : Fin n) : Fin n :=
  (insert i (Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (π i) (π j))).max'
    (Finset.insert_nonempty i _)

/-- Definitional unfolding lemma for `lastNeighborIndex`. -/
theorem lastNeighborIndex_def (i : Fin n) :
    lastNeighborIndex G π i =
      (insert i (Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (π i) (π j))).max'
        (Finset.insert_nonempty i _) := by rfl

/-- Lower bound `i ≤ lastNeighborIndex G π i`. -/
theorem le_lastNeighborIndex (i : Fin n) : i ≤ lastNeighborIndex G π i := by
  rw [lastNeighborIndex_def]
  exact Finset.le_max' _ i (Finset.mem_insert_self i _)

/-- Every neighbor `π j` of `π i` with `i ≤ j` satisfies `j ≤ lastNeighborIndex G π i`. -/
theorem le_lastNeighborIndex_of_adj {i j : Fin n} (hij : i ≤ j) (hadj : G.Adj (π i) (π j)) :
    j ≤ lastNeighborIndex G π i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_lastNeighborIndex G π i
  · rw [lastNeighborIndex_def]
    exact Finset.le_max' _ j (Finset.mem_insert_of_mem (by simp [hlt, hadj]))

/-- Either `lastNeighborIndex G π i = i`, or `i < lastNeighborIndex G π i` and `π i` is adjacent to
`π (lastNeighborIndex G π i)`. -/
theorem lastNeighborIndex_eq_or_adj (i : Fin n) :
    lastNeighborIndex G π i = i ∨
      (i < lastNeighborIndex G π i ∧ G.Adj (π i) (π (lastNeighborIndex G π i))) := by
  have hmem := Finset.max'_mem
    (insert i (Finset.univ.filter fun j : Fin n ↦ i < j ∧ G.Adj (π i) (π j)))
    (Finset.insert_nonempty i _)
  rw [← lastNeighborIndex_def] at hmem
  rcases Finset.mem_insert.mp hmem with heq | hfilt
  · exact Or.inl heq
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfilt
    exact Or.inr hfilt

/-- Exact interval characterization of frontier-bag membership: `π i ∈ frontierBag G π t` if and
only if `i ≤ t` and `t ≤ lastNeighborIndex G π i`. -/
theorem mem_frontierBag_iff (i t : Fin n) :
    π i ∈ frontierBag G π t ↔ i ≤ t ∧ t ≤ lastNeighborIndex G π i := by
  rw [mem_frontierBag, π.apply_eq_iff_eq, apply_mem_activeFrontier_iff]
  refine ⟨?_, fun ⟨hit, htl⟩ ↦ ?_⟩
  · rintro (rfl | ⟨hit, j, htj, hadj⟩)
    · exact ⟨le_rfl, le_lastNeighborIndex G π i⟩
    · exact ⟨hit.le, htj.trans (le_lastNeighborIndex_of_adj G π (hit.le.trans htj) hadj)⟩
  · rcases eq_or_lt_of_le hit with rfl | hlt
    · exact Or.inl rfl
    · right
      rcases lastNeighborIndex_eq_or_adj G π i with heq | ⟨_, hadj⟩
      · exact absurd (htl.trans_eq heq) (not_le_of_gt hlt)
      · exact ⟨hlt, lastNeighborIndex G π i, htl, hadj⟩

/-- Induced frontier width `w_G(π) = max_t |ℱ_t(π)|` associated with vertex ordering `π`. -/
def frontierWidth : ℕ :=
  Finset.univ.sup fun t : Fin n ↦ (activeFrontier G π t).card

/-- Definitional unfolding lemma for `frontierWidth`. -/
theorem frontierWidth_def :
    frontierWidth G π = Finset.univ.sup fun t : Fin n ↦ (activeFrontier G π t).card := by rfl

/-- Every active frontier has cardinality at most `frontierWidth G π`. -/
theorem card_activeFrontier_le_frontierWidth (t : Fin n) :
    (activeFrontier G π t).card ≤ frontierWidth G π := by
  rw [frontierWidth_def]
  exact Finset.le_sup (f := fun s : Fin n ↦ (activeFrontier G π s).card) (Finset.mem_univ t)

@[simp]
theorem frontierWidth_le_iff {k : ℕ} :
    frontierWidth G π ≤ k ↔ ∀ t : Fin n, (activeFrontier G π t).card ≤ k := by
  rw [frontierWidth_def, Finset.sup_le_iff]; simp

/-- When `1 ≤ n`, `frontierWidth G π` is achieved by `(activeFrontier G π t).card` at some `t`. -/
theorem exists_card_activeFrontier_eq_frontierWidth (hn : 1 ≤ n) :
    ∃ t : Fin n, (activeFrontier G π t).card = frontierWidth G π := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun s : Fin n ↦ (activeFrontier G π s).card)
  exact ⟨t, ht.symm.trans (frontierWidth_def G π).symm⟩

/-- For `1 ≤ n`, the frontier bags `(frontierBag G π t)_{t : Fin n}` form a path decomposition of
`G`. -/
theorem isPathDecomposition_frontierBag (hn : 1 ≤ n) :
    G.IsPathDecomposition (fun t : Fin n ↦ (frontierBag G π t : Set (Fin n))) := by
  rw [SimpleGraph.isPathDecomposition_iff]
  refine ⟨hn, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨π.symm v, by simp⟩
  · intro u v hadj
    let i : Fin n := π.symm u
    let j : Fin n := π.symm v
    have hi : π i = u := π.apply_symm_apply u
    have hj : π j = v := π.apply_symm_apply v
    have hij_ne : i ≠ j := fun heq ↦ hadj.ne (hi.symm.trans ((congrArg π heq).trans hj))
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · refine ⟨j, ?_, ?_⟩
      · simp only [Finset.mem_coe, ← hi, mem_frontierBag, apply_mem_activeFrontier_iff]
        exact Or.inr ⟨hlt, j, le_rfl, by rwa [hi, hj]⟩
      · simp [← hj]
    · refine ⟨i, ?_, ?_⟩
      · simp [← hi]
      · simp only [Finset.mem_coe, ← hj, mem_frontierBag, apply_mem_activeFrontier_iff]
        exact Or.inr ⟨hgt, i, le_rfl, by rw [hj, hi]; exact hadj.symm⟩
  · intro t₁ t₂ t₃ h₁₂ h₂₃ v ⟨hv₁, hv₃⟩
    simp only [Finset.mem_coe] at hv₁ hv₃ ⊢
    have hv_eq : π (π.symm v) = v := π.apply_symm_apply v
    rw [← hv_eq, mem_frontierBag_iff] at hv₁ hv₃ ⊢
    exact ⟨hv₁.1.trans h₁₂, h₂₃.trans hv₃.2⟩

/-- For `1 ≤ n`, the frontier bags of `π` form a path decomposition of `G` of width at most
`frontierWidth G π`. -/
theorem isPathDecompositionOfWidthLe_frontierBag (hn : 1 ≤ n) :
    G.IsPathDecompositionOfWidthLe (fun t : Fin n ↦ (frontierBag G π t : Set (Fin n)))
      (frontierWidth G π) := by
  rw [SimpleGraph.isPathDecompositionOfWidthLe_iff]
  refine ⟨isPathDecomposition_frontierBag G π hn, fun t ↦ ⟨(frontierBag G π t).finite_toSet, ?_⟩⟩
  rw [Set.ncard_coe_finset, card_frontierBag]
  exact Nat.add_le_add_right (card_activeFrontier_le_frontierWidth G π t) 1

/-- Every vertex ordering `π` upper-bounds `G.pathwidth` by `frontierWidth G π`. -/
theorem pathwidth_le_frontierWidth : G.pathwidth ≤ frontierWidth G π := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := G.pathwidth_le_natCard_sub_one
    simp at hle; omega
  · exact SimpleGraph.pathwidth_le_iff.mpr
      ⟨n, fun t ↦ (frontierBag G π t : Set (Fin n)),
        isPathDecompositionOfWidthLe_frontierBag G π hn⟩

/-- Every width-`≤ k` path decomposition of `G` induces a vertex permutation `π` (sorting vertices
by `firstVertexBag`) with `frontierWidth G π ≤ k`. -/
theorem exists_perm_frontierWidth_le_of_hasPathwidthLe {k : ℕ} (hk : G.HasPathwidthLe k) :
    ∃ π : Equiv.Perm (Fin n), frontierWidth G π ≤ k := by
  rcases hk with ⟨m, X, hPD, hbags⟩
  let τ : Fin n → Fin m := firstVertexBag hPD
  let π₀ : Equiv.Perm (Fin n) := Tuple.sort τ
  have hmono : Monotone (τ ∘ π₀) := Tuple.monotone_sort τ
  refine ⟨π₀, (frontierWidth_le_iff G π₀).mpr fun t ↦ ?_⟩
  let s : Fin m := τ (π₀ t)
  have hsub : (frontierBag G π₀ t : Set (Fin n)) ⊆ X s := by
    intro v hv
    rw [Finset.mem_coe, mem_frontierBag] at hv
    rcases hv with rfl | hv_act
    · exact mem_bag_firstVertexBag hPD (π₀ t)
    · obtain ⟨i, hit, rfl, j, htj, hadj⟩ := (mem_activeFrontier_iff G π₀ t v).mp hv_act
      have his : τ (π₀ i) ≤ s := hmono hit.le
      have hstj : s ≤ τ (π₀ j) := hmono htj
      obtain ⟨u, hiu, hju⟩ := hPD.exists_bag_of_adj hadj
      exact hPD.inter_subset_of_le his (hstj.trans (firstVertexBag_le hPD hju))
        ⟨mem_bag_firstVertexBag hPD (π₀ i), hiu⟩
  have hcard : (frontierBag G π₀ t : Set (Fin n)).ncard ≤ (X s).ncard :=
    Set.ncard_le_ncard hsub (hbags s).1
  rw [Set.ncard_coe_finset, card_frontierBag] at hcard
  have hbag_le : (X s).ncard ≤ k + 1 := (hbags s).2
  omega

/-- Kinnersley's vertex-separation theorem (attainment): there exists a vertex ordering `π` whose
induced frontier width equals `G.pathwidth`. -/
theorem exists_perm_frontierWidth_eq_pathwidth :
    ∃ π : Equiv.Perm (Fin n), frontierWidth G π = G.pathwidth := by
  obtain ⟨π₀, hle⟩ := exists_perm_frontierWidth_le_of_hasPathwidthLe G G.hasPathwidthLe_pathwidth
  exact ⟨π₀, le_antisymm hle (pathwidth_le_frontierWidth G π₀)⟩

/-- Kinnersley's vertex-separation characterization: the pathwidth of `G` equals the minimum of
`frontierWidth G π` over all vertex orderings `π : Equiv.Perm (Fin n)`. -/
theorem pathwidth_eq_inf_frontierWidth :
    G.pathwidth = Finset.univ.inf' Finset.univ_nonempty (frontierWidth G) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    exact fun π₀ _ ↦ pathwidth_le_frontierWidth G π₀
  · obtain ⟨π₀, hπ⟩ := exists_perm_frontierWidth_eq_pathwidth G
    rw [← hπ]
    exact Finset.inf'_le (frontierWidth G) (Finset.mem_univ π₀)

end ActiveFrontierAndKinnersley

section PairwiseEnergyAndLayeredDAG

/-- General binary pairwise energy `W(z) = ∑_i θ_i(z_i) + ∑_{e ∈ E} θ_e(z_i, z_j)` over an
undirected interaction graph `G : SimpleGraph V`. -/
def pairwiseGraphEnergy {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j a b, θPair i j a b = θPair j i b a) (z : V → ZMod 2) : ℝ :=
  (∑ i : V, θUnary i (z i)) +
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e

/-- Definitional unfolding lemma for `pairwiseGraphEnergy`. -/
theorem pairwiseGraphEnergy_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j a b, θPair i j a b = θPair j i b a) :
    pairwiseGraphEnergy G θUnary θPair hSymm = fun z ↦
      (∑ i : V, θUnary i (z i)) +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e := by
  rfl

@[simp]
theorem pairwiseGraphEnergy_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j a b, θPair i j a b = θPair j i b a) (z : V → ZMod 2) :
    pairwiseGraphEnergy G θUnary θPair hSymm z =
      (∑ i : V, θUnary i (z i)) +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e := by
  rfl

/-- Exact specialization of `pairwiseGraphEnergy` on `precisionGraph Q` to the Gaussian
pseudo-Boolean noise-effect metric `quadMetric Q r z` when `Q` is symmetric. -/
theorem quadMetric_eq_pairwiseGraphEnergy {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n)) (z : Fin n → ZMod 2) :
    quadMetric Q r z =
      pairwiseGraphEnergy (precisionGraph Q)
        (fun i b ↦ unaryCoeff Q r i * bitToReal b)
        (fun i j bi bj ↦ pairwiseCoeff Q r i j * bitToReal bi * bitToReal bj)
        (fun i j bi bj ↦ by rw [pairwiseCoeff_symm hQ r j i]; ring) z := by
  rw [quadMetric_eq_sum_edgeFinset hQ r z, pairwiseGraphEnergy_apply]

/-- Binary bag-assignment state space `{0, 1}^B` for a finite vertex subset `B : Finset V`. -/
abbrev BagState {V : Type*} (B : Finset V) : Type _ := ↥B → ZMod 2

/-- Number of binary bag-assignment states in a bag `B` equals `2 ^ B.card`. -/
theorem card_bagState {V : Type*} [DecidableEq V] (B : Finset V) :
    Fintype.card (BagState B) = 2 ^ B.card := by simp

/-- In any width-`≤ w` path decomposition, each layer has at most `2 ^ (w + 1)` bag-assignment
states. -/
theorem card_bagState_le_of_isPathDecompositionOfWidthLe {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m w : ℕ} {X : Fin m → Finset V}
    (hX : G.IsPathDecompositionOfWidthLe (fun t ↦ (X t : Set V)) w) (t : Fin m) :
    Fintype.card (BagState (X t)) ≤ 2 ^ (w + 1) := by
  rw [card_bagState]
  have hcard : (X t).card ≤ w + 1 := by
    have hncard := (hX.2 t).2
    rwa [Set.ncard_coe_finset] at hncard
  exact Nat.pow_le_pow_right (by omega) hcard

/-- Restriction `z|_B` of a global binary assignment `z : V → ZMod 2` to a bag `B : Finset V`. -/
def bagRestrict {V : Type*} (B : Finset V) (z : V → ZMod 2) : BagState B := fun v ↦ z v.1

/-- Definitional unfolding lemma for `bagRestrict`. -/
theorem bagRestrict_def {V : Type*} (B : Finset V) :
    bagRestrict B = fun (z : V → ZMod 2) (v : ↥B) ↦ z v.1 := by rfl

@[simp]
theorem bagRestrict_apply {V : Type*} (B : Finset V) (z : V → ZMod 2) (v : ↥B) :
    bagRestrict B z v = z v.1 := by rfl

/-- Zero-padded extension of a local bag assignment `a : BagState B` to `V → ZMod 2`. -/
def bagExtendZero {V : Type*} [DecidableEq V] {B : Finset V} (a : BagState B) (v : V) : ZMod 2 :=
  if hv : v ∈ B then a ⟨v, hv⟩ else 0

/-- Definitional unfolding lemma for `bagExtendZero`. -/
theorem bagExtendZero_def {V : Type*} [DecidableEq V] {B : Finset V} (a : BagState B) :
    bagExtendZero a = fun v ↦ if hv : v ∈ B then a ⟨v, hv⟩ else 0 := by rfl

@[simp]
theorem bagExtendZero_of_mem {V : Type*} [DecidableEq V] {B : Finset V} (a : BagState B)
    {v : V} (hv : v ∈ B) : bagExtendZero a v = a ⟨v, hv⟩ := by
  simp [bagExtendZero_def, hv]

@[simp]
theorem bagExtendZero_of_notMem {V : Type*} [DecidableEq V] {B : Finset V} (a : BagState B)
    {v : V} (hv : v ∉ B) : bagExtendZero a v = 0 := by
  simp [bagExtendZero_def, hv]

/-- Compatibility predicate `a|_{s ∩ t} = b|_{s ∩ t}` between local bag assignments `a : BagState s`
and `b : BagState t`. -/
def BagCompatible {V : Type*} {s t : Finset V} (a : BagState s) (b : BagState t) : Prop :=
  ∀ (v : V) (hvs : v ∈ s) (hvt : v ∈ t), a ⟨v, hvs⟩ = b ⟨v, hvt⟩

/-- Definitional unfolding lemma for `BagCompatible`. -/
theorem bagCompatible_def {V : Type*} {s t : Finset V} (a : BagState s) (b : BagState t) :
    BagCompatible a b = ∀ (v : V) (hvs : v ∈ s) (hvt : v ∈ t), a ⟨v, hvs⟩ = b ⟨v, hvt⟩ := by rfl

@[simp]
theorem bagCompatible_iff {V : Type*} {s t : Finset V} (a : BagState s) (b : BagState t) :
    BagCompatible a b ↔ ∀ (v : V) (hvs : v ∈ s) (hvt : v ∈ t), a ⟨v, hvs⟩ = b ⟨v, hvt⟩ := by rfl

/-- Computable decidability instance for `BagCompatible` when `V` has decidable equality. -/
instance instDecidableBagCompatible {V : Type*} [DecidableEq V] {s t : Finset V}
    (a : BagState s) (b : BagState t) : Decidable (BagCompatible a b) :=
  decidable_of_iff (∀ u : ↥s, ∀ hut : u.1 ∈ t, a u = b ⟨u.1, hut⟩)
    ⟨fun h ↦ (bagCompatible_iff a b).mpr fun v hvs hvt ↦ h ⟨v, hvs⟩ hvt,
      fun h u hut ↦ (bagCompatible_iff a b).mp h u.1 u.2 hut⟩

theorem BagCompatible.refl {V : Type*} {s : Finset V} (a : BagState s) :
    BagCompatible a a := by
  rw [bagCompatible_iff]; intro _ _ _; rfl

theorem BagCompatible.symm {V : Type*} {s t : Finset V} {a : BagState s} {b : BagState t}
    (h : BagCompatible a b) : BagCompatible b a := by
  rw [bagCompatible_iff] at h ⊢
  exact fun v hvt hvs ↦ (h v hvs hvt).symm

/-- Restrictions of any global assignment `z : V → ZMod 2` to two bags are compatible. -/
theorem bagCompatible_bagRestrict {V : Type*} (s t : Finset V) (z : V → ZMod 2) :
    BagCompatible (bagRestrict s z) (bagRestrict t z) := by
  rw [bagCompatible_iff]; intro _ _ _; rfl

/-- Source-to-sink path `(a_0, ..., a_{m-1})` in the layered bag-assignment DAG associated with a
bag sequence `X : Fin m → Finset V`. -/
@[ext]
structure PathDecompPath {V : Type*} {m : ℕ} (X : Fin m → Finset V) where
  /-- Bag-assignment state selected in each layer `t : Fin m`. -/
  states : ∀ t : Fin m, BagState (X t)
  /-- Pairwise consistency on `X t ∩ X (t + 1)` across consecutive layers. -/
  compatible : ∀ (t : Fin m) (ht : (t : ℕ) + 1 < m),
    BagCompatible (states t) (states ⟨(t : ℕ) + 1, ht⟩)

instance instDecidableEqPathDecompPath {V : Type*} {m : ℕ} (X : Fin m → Finset V) :
    DecidableEq (PathDecompPath X) :=
  fun P Q ↦ decidable_of_iff (P.states = Q.states) PathDecompPath.ext_iff.symm

/-- Finite enumeration instance for `PathDecompPath X` when `V` has decidable equality. -/
instance instFintypePathDecompPath {V : Type*} [DecidableEq V] {m : ℕ}
    (X : Fin m → Finset V) : Fintype (PathDecompPath X) :=
  Fintype.ofEquiv
    {states : ∀ t : Fin m, BagState (X t) //
      ∀ (t : Fin m) (ht : (t : ℕ) + 1 < m), BagCompatible (states t) (states ⟨(t : ℕ) + 1, ht⟩)}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun P ↦ ⟨P.states, P.compatible⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

section PathBijection

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {X : Fin m → Finset V}

/-- In a path decomposition, interval connectedness of `{t | v ∈ X t}` forces any consistent path
`P : PathDecompPath X` to assign the same bit to `v` across all bags containing `v`. -/
theorem PathDecompPath.states_eq_of_mem (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) {v : V} {s t : Fin m} (hvs : v ∈ X s) (hvt : v ∈ X t) :
    P.states s ⟨v, hvs⟩ = P.states t ⟨v, hvt⟩ := by
  have step : ∀ (d : ℕ) {a b : Fin m} (hva : v ∈ X a) (hvb : v ∈ X b),
      (a : ℕ) + d = (b : ℕ) → P.states a ⟨v, hva⟩ = P.states b ⟨v, hvb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b hva hvb heq
      obtain rfl : a = b := Fin.ext (by omega)
      rfl
    | succ d ih =>
      intro a b hva hvb heq
      have hclt : (a : ℕ) + d + 1 < m := by omega
      obtain rfl : b = ⟨(a : ℕ) + d + 1, hclt⟩ := Fin.ext (by dsimp only; omega)
      let c : Fin m := ⟨(a : ℕ) + d, by omega⟩
      have hvc : v ∈ X c := Finset.mem_coe.mp
        (hX.inter_subset_of_le (i := a) (j := c) (l := ⟨(a : ℕ) + d + 1, hclt⟩)
          (Fin.le_def.mpr (by dsimp [c]; omega))
          (Fin.le_def.mpr (by dsimp [c]; omega))
          ⟨Finset.mem_coe.mpr hva, Finset.mem_coe.mpr hvb⟩)
      exact (ih hva hvc rfl).trans ((bagCompatible_iff _ _).mp (P.compatible c hclt) v hvc hvb)
  rcases le_total s t with hst | hts
  · exact step ((t : ℕ) - (s : ℕ)) hvs hvt (by have := Fin.le_def.mp hst; omega)
  · exact (step ((s : ℕ) - (t : ℕ)) hvt hvs (by have := Fin.le_def.mp hts; omega)).symm

/-- Global binary assignment `z : V → ZMod 2` induced by a consistent source-to-sink path
`P : PathDecompPath X`. -/
noncomputable def pathDecompAssignment (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) : V → ZMod 2 :=
  fun v ↦ P.states (firstVertexBag hX v) ⟨v, Finset.mem_coe.mp (mem_bag_firstVertexBag hX v)⟩

/-- Definitional unfolding lemma for `pathDecompAssignment`. -/
theorem pathDecompAssignment_def (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) :
    pathDecompAssignment hX P = fun v ↦ P.states (firstVertexBag hX v)
      ⟨v, Finset.mem_coe.mp (mem_bag_firstVertexBag hX v)⟩ := by rfl

/-- Evaluating `pathDecompAssignment hX P` at any `v ∈ X t` recovers `P.states t ⟨v, hvt⟩`. -/
theorem pathDecompAssignment_apply_of_mem (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) {v : V} {t : Fin m} (hvt : v ∈ X t) :
    pathDecompAssignment hX P v = P.states t ⟨v, hvt⟩ := by
  rw [pathDecompAssignment_def]
  exact P.states_eq_of_mem hX (Finset.mem_coe.mp (mem_bag_firstVertexBag hX v)) hvt

@[simp]
theorem bagRestrict_pathDecompAssignment (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) (t : Fin m) :
    bagRestrict (X t) (pathDecompAssignment hX P) = P.states t := by
  ext ⟨v, hvt⟩; exact pathDecompAssignment_apply_of_mem hX P hvt

/-- Canonical source-to-sink path `(z|_{X 0}, ..., z|_{X (m - 1)})` induced by a global binary
assignment `z : V → ZMod 2`. -/
def pathDecompPathOfAssignment (X : Fin m → Finset V) (z : V → ZMod 2) : PathDecompPath X where
  states t := bagRestrict (X t) z
  compatible t ht := bagCompatible_bagRestrict (X t) (X ⟨(t : ℕ) + 1, ht⟩) z

@[simp]
theorem pathDecompPathOfAssignment_states (X : Fin m → Finset V) (z : V → ZMod 2) (t : Fin m) :
    (pathDecompPathOfAssignment X z).states t = bagRestrict (X t) z := by rfl

/-- Explicit bijection between source-to-sink paths `PathDecompPath X` in the layered
bag-assignment DAG and global binary assignments `V → ZMod 2`. -/
noncomputable def pathDecompPathEquiv (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V))) :
    PathDecompPath X ≃ (V → ZMod 2) where
  toFun := pathDecompAssignment hX
  invFun := pathDecompPathOfAssignment X
  left_inv P := by
    ext t u
    rw [pathDecompPathOfAssignment_states, bagRestrict_apply]
    exact pathDecompAssignment_apply_of_mem hX P u.2
  right_inv z := by
    ext v
    rw [pathDecompAssignment_def]
    dsimp only
    rw [pathDecompPathOfAssignment_states, bagRestrict_apply]

@[simp]
theorem pathDecompPathEquiv_apply (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (P : PathDecompPath X) : pathDecompPathEquiv hX P = pathDecompAssignment hX P := by rfl

@[simp]
theorem pathDecompPathEquiv_symm_apply (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (z : V → ZMod 2) : (pathDecompPathEquiv hX).symm z = pathDecompPathOfAssignment X z := by rfl

/-- Number of source-to-sink paths in the bag-assignment DAG equals `2 ^ Fintype.card V`. -/
theorem card_pathDecompPath [Fintype V] [DecidableEq V]
    (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V))) :
    Fintype.card (PathDecompPath X) = 2 ^ Fintype.card V := by
  rw [Fintype.card_congr (pathDecompPathEquiv hX)]; simp

end PathBijection

/-- Each vertex unary term is assigned to a unique bag index `t : Fin m`. -/
theorem existsUnique_bag_firstVertexBag {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} (hX : G.IsPathDecomposition X) (i : V) :
    ∃! t : Fin m, firstVertexBag hX i = t :=
  ⟨firstVertexBag hX i, rfl, fun _ ht ↦ ht.symm⟩

/-- Each edge pairwise term is assigned to a unique bag index `t : Fin m`. -/
theorem existsUnique_bag_firstEdgeBag {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {X : Fin m → Set V} (hX : G.IsPathDecomposition X) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! t : Fin m, firstEdgeBag hX he = t :=
  ⟨firstEdgeBag hX he, rfl, fun _ ht ↦ ht.symm⟩

section BagCostAndEnumeration

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {X : Fin m → Finset V}

/-- Local bag cost `λ_t(a)` assigning each unary potential `θ_i` to its unique first bag
`firstVertexBag hX i = t` and each edge potential `θ_e` to its unique first bag
`firstEdgeBag hX he = t`. -/
noncomputable def bagLocalCost (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x)
    (t : Fin m) (a : BagState (X t)) : ℝ :=
  (∑ i : V, if firstVertexBag hX i = t then θUnary i (bagExtendZero a i) else 0) +
    ∑ e ∈ G.edgeFinset.attach,
      if firstEdgeBag hX (G.mem_edgeFinset.mp e.2) = t then
        Sym2.lift
          ⟨fun i j ↦ θPair i j (bagExtendZero a i) (bagExtendZero a j),
            fun i j ↦ hSymm i j _ _⟩ e.1
      else 0

/-- Definitional unfolding lemma for `bagLocalCost`. -/
theorem bagLocalCost_def (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (t : Fin m) :
    bagLocalCost hX θUnary θPair hSymm t = fun a ↦
      (∑ i : V, if firstVertexBag hX i = t then θUnary i (bagExtendZero a i) else 0) +
        ∑ e ∈ G.edgeFinset.attach,
          if firstEdgeBag hX (G.mem_edgeFinset.mp e.2) = t then
            Sym2.lift
              ⟨fun i j ↦ θPair i j (bagExtendZero a i) (bagExtendZero a j),
                fun i j ↦ hSymm i j _ _⟩ e.1
          else 0 := by rfl

@[simp]
theorem bagLocalCost_apply (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (t : Fin m) (a : BagState (X t)) :
    bagLocalCost hX θUnary θPair hSymm t a =
      (∑ i : V, if firstVertexBag hX i = t then θUnary i (bagExtendZero a i) else 0) +
        ∑ e ∈ G.edgeFinset.attach,
          if firstEdgeBag hX (G.mem_edgeFinset.mp e.2) = t then
            Sym2.lift
              ⟨fun i j ↦ θPair i j (bagExtendZero a i) (bagExtendZero a j),
                fun i j ↦ hSymm i j _ _⟩ e.1
          else 0 := by rfl

theorem bagLocalCost_bagRestrict (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (t : Fin m) (z : V → ZMod 2) :
    bagLocalCost hX θUnary θPair hSymm t (bagRestrict (X t) z) =
      (∑ i : V, if firstVertexBag hX i = t then θUnary i (z i) else 0) +
        ∑ e ∈ G.edgeFinset.attach,
          if firstEdgeBag hX (G.mem_edgeFinset.mp e.2) = t then
            Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e.1
          else 0 := by
  rw [bagLocalCost_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · have hi : i ∈ X t := Finset.mem_coe.mp (h ▸ mem_bag_firstVertexBag hX i)
      rw [bagExtendZero_of_mem _ hi, bagRestrict_apply]
    · rfl
  · refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    split_ifs with h
    · have he_mem : ∀ v ∈ e, v ∈ X t := fun v hv ↦
        Finset.mem_coe.mp (h ▸ mem_bag_firstEdgeBag hX (G.mem_edgeFinset.mp he) hv)
      induction e using Sym2.ind with
      | _ i j =>
        change θPair i j (bagExtendZero (bagRestrict (X t) z) i)
            (bagExtendZero (bagRestrict (X t) z) j) = θPair i j (z i) (z j)
        rw [bagExtendZero_of_mem _ (he_mem i (Sym2.mem_mk_left i j)),
          bagExtendZero_of_mem _ (he_mem j (Sym2.mem_mk_right i j)),
          bagRestrict_apply, bagRestrict_apply]
    · rfl

/-- Total cost `∑_t λ_t(a_t)` of a source-to-sink path `P : PathDecompPath X` in the layered
bag-assignment DAG. -/
noncomputable def pathDecompPathCost (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (P : PathDecompPath X) : ℝ :=
  ∑ t : Fin m, bagLocalCost hX θUnary θPair hSymm t (P.states t)

/-- Definitional unfolding lemma for `pathDecompPathCost`. -/
theorem pathDecompPathCost_def (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) :
    pathDecompPathCost hX θUnary θPair hSymm = fun P ↦
      ∑ t : Fin m, bagLocalCost hX θUnary θPair hSymm t (P.states t) := by rfl

@[simp]
theorem pathDecompPathCost_apply (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (P : PathDecompPath X) :
    pathDecompPathCost hX θUnary θPair hSymm P =
      ∑ t : Fin m, bagLocalCost hX θUnary θPair hSymm t (P.states t) := by rfl

/-- Decomposition of `pathDecompPathCost` into source-to-first-layer edge cost `λ_0(a_0)`,
inter-layer transition costs `∑_{s < m - 1} λ_{s + 1}(a_{s + 1})`, and zero sink-edge cost. -/
theorem pathDecompPathCost_eq_source_transitions_sink
    (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (P : PathDecompPath X) :
    pathDecompPathCost hX θUnary θPair hSymm P =
      bagLocalCost hX θUnary θPair hSymm ⟨0, hX.one_le⟩ (P.states ⟨0, hX.one_le⟩) +
        (∑ s : Fin (m - 1),
          bagLocalCost hX θUnary θPair hSymm ⟨(s : ℕ) + 1, by have := hX.one_le; omega⟩
            (P.states ⟨(s : ℕ) + 1, by have := hX.one_le; omega⟩)) + 0 := by
  rw [add_zero, pathDecompPathCost_apply]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hX.one_le).symm⟩
  rw [Fin.sum_univ_succ]
  rfl

/-- Exact path-cost identity on restricted global assignments: the total local cost along
`(z|_{X t})_t` equals `pairwiseGraphEnergy G θUnary θPair hSymm z`. -/
theorem pathDecompPathCost_symm (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (z : V → ZMod 2) :
    pathDecompPathCost hX θUnary θPair hSymm ((pathDecompPathEquiv hX).symm z) =
      pairwiseGraphEnergy G θUnary θPair hSymm z := by
  rw [pathDecompPathCost_apply, pairwiseGraphEnergy_apply]
  simp_rw [pathDecompPathEquiv_symm_apply, pathDecompPathOfAssignment_states,
    bagLocalCost_bagRestrict, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  · rw [Finset.sum_comm]
    have hattach : (∑ e ∈ G.edgeFinset.attach, ∑ t : Fin m,
        if firstEdgeBag hX (G.mem_edgeFinset.mp e.2) = t then
          Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e.1
        else 0) =
        ∑ e ∈ G.edgeFinset.attach,
          Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e.1 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; simp
    rw [hattach]
    exact Finset.sum_attach G.edgeFinset (fun e ↦
      Sym2.lift ⟨fun i j ↦ θPair i j (z i) (z j), fun i j ↦ hSymm i j (z i) (z j)⟩ e)

/-- Exact path-decomposition cost representation: for every consistent source-to-sink path
`P : PathDecompPath X`, its total layered cost equals `pairwiseGraphEnergy` evaluated at the
corresponding global assignment `pathDecompPathEquiv hX P`. -/
theorem pathDecompPathCost_eq_pairwiseGraphEnergy
    (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) (P : PathDecompPath X) :
    pathDecompPathCost hX θUnary θPair hSymm P =
      pairwiseGraphEnergy G θUnary θPair hSymm (pathDecompPathEquiv hX P) := by
  have h := pathDecompPathCost_symm hX θUnary θPair hSymm (pathDecompPathEquiv hX P)
  rwa [Equiv.symm_apply_apply] at h

/-- Sum-product partition-function factorization: summing `exp(-W(z))` over all binary assignments
`z : V → ZMod 2` equals summing `∏_t exp(-λ_t(a_t))` over all consistent paths
`P : PathDecompPath X`. -/
theorem sum_exp_neg_pairwiseGraphEnergy_eq (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x) :
    (∑ z : V → ZMod 2, Real.exp (- pairwiseGraphEnergy G θUnary θPair hSymm z)) =
      ∑ P : PathDecompPath X,
        ∏ t : Fin m, Real.exp (- bagLocalCost hX θUnary θPair hSymm t (P.states t)) := by
  rw [← Equiv.sum_comp (pathDecompPathEquiv hX)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [← pathDecompPathCost_eq_pairwiseGraphEnergy, pathDecompPathCost_apply,
    ← Finset.sum_neg_distrib, Real.exp_sum]

/-- Ordered-enumeration preservation for general pairwise energies: any bijection enumerating
source-to-sink paths `PathDecompPath X` in nondecreasing `pathDecompPathCost` maps via
`pathDecompPathEquiv hX` to a bijection enumerating `V → ZMod 2` in nondecreasing
`pairwiseGraphEnergy`. -/
theorem bijective_and_monotone_of_pathDecomp_enum
    (hX : G.IsPathDecomposition (fun t ↦ (X t : Set V)))
    (θUnary : V → ZMod 2 → ℝ) (θPair : V → V → ZMod 2 → ZMod 2 → ℝ)
    (hSymm : ∀ i j x y, θPair i j x y = θPair j i y x)
    {Pseq : Fin (2 ^ Fintype.card V) → PathDecompPath X}
    (hbij : Function.Bijective Pseq)
    (hmono : Monotone fun q ↦ pathDecompPathCost hX θUnary θPair hSymm (Pseq q)) :
    Function.Bijective (fun q ↦ pathDecompPathEquiv hX (Pseq q)) ∧
      Monotone (fun q ↦
        pairwiseGraphEnergy G θUnary θPair hSymm (pathDecompPathEquiv hX (Pseq q))) := by
  refine ⟨(pathDecompPathEquiv hX).bijective.comp hbij, fun q₁ q₂ hle ↦ ?_⟩
  have hcost := hmono hle
  dsimp only at hcost ⊢
  rwa [pathDecompPathCost_eq_pairwiseGraphEnergy,
    pathDecompPathCost_eq_pairwiseGraphEnergy] at hcost

end BagCostAndEnumeration

/-- Specialization of `pathDecompPathCost_eq_pairwiseGraphEnergy` to `precisionGraph Q` and
`quadMetric Q r`. -/
theorem pathDecompPathCost_precisionGraph_eq_quadMetric {n m : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (r : EuclideanSpace ℝ (Fin n))
    {X : Fin m → Finset (Fin n)}
    (hX : (precisionGraph Q).IsPathDecomposition (fun t ↦ (X t : Set (Fin n))))
    (P : PathDecompPath X) :
    pathDecompPathCost hX
        (fun i b ↦ unaryCoeff Q r i * bitToReal b)
        (fun i j bi bj ↦ pairwiseCoeff Q r i j * bitToReal bi * bitToReal bj)
        (fun i j bi bj ↦ by rw [pairwiseCoeff_symm hQ r j i]; ring) P =
      quadMetric Q r (pathDecompPathEquiv hX P) := by
  rw [pathDecompPathCost_eq_pairwiseGraphEnergy, ← quadMetric_eq_pairwiseGraphEnergy hQ r]

/-- LP-GRAND likelihood-ordered enumeration consequence on `precisionGraph cov⁻¹`: a nondecreasing
complete enumeration of consistent paths `PathDecompPath X` induces a bijection on noise-effect
patterns `Fin n → ZMod 2` nondecreasing in `quadMetric cov⁻¹ r` and `candidateEnergy cov⁻¹ r`, and
nonincreasing in Gaussian conditional likelihood `multivariateGaussianPDFReal` of the induced
candidate words `candidateWord (hardDecision r) (seq q)`. -/
theorem lpGrand_ordering_of_pathDecomp_enum {n m : ℕ} {cov : Matrix (Fin n) (Fin n) ℝ}
    (hcov : cov.PosDef) (r : EuclideanSpace ℝ (Fin n))
    {X : Fin m → Finset (Fin n)}
    (hX : (precisionGraph cov⁻¹).IsPathDecomposition (fun t ↦ (X t : Set (Fin n))))
    {Pseq : Fin (2 ^ n) → PathDecompPath X}
    (hbij : Function.Bijective Pseq)
    (hmono : Monotone fun q ↦
      pathDecompPathCost hX
        (fun i b ↦ unaryCoeff cov⁻¹ r i * bitToReal b)
        (fun i j bi bj ↦ pairwiseCoeff cov⁻¹ r i j * bitToReal bi * bitToReal bj)
        (fun i j bi bj ↦ by
          rw [pairwiseCoeff_symm hcov.inv.isHermitian.isSymm r j i]; ring)
        (Pseq q)) :
    let seq : Fin (2 ^ n) → (Fin n → ZMod 2) := fun q ↦ pathDecompPathEquiv hX (Pseq q)
    Function.Bijective seq ∧
      Monotone (fun q ↦ quadMetric cov⁻¹ r (seq q)) ∧
      Monotone (fun q ↦ candidateEnergy cov⁻¹ r (seq q)) ∧
      Antitone (fun q ↦
        TauCeti.Probability.multivariateGaussianPDFReal
          (bpskMod (candidateWord (hardDecision r) (seq q))) cov r) := by
  have hQ : (cov⁻¹).IsSymm := hcov.inv.isHermitian.isSymm
  intro seq
  have hseq_bij : Function.Bijective seq := (pathDecompPathEquiv hX).bijective.comp hbij
  have hseq_quad : Monotone (fun q ↦ quadMetric cov⁻¹ r (seq q)) := by
    intro q₁ q₂ hle
    have hcost := hmono hle
    dsimp only at hcost ⊢
    rwa [pathDecompPathCost_precisionGraph_eq_quadMetric hQ r hX,
      pathDecompPathCost_precisionGraph_eq_quadMetric hQ r hX] at hcost
  have hseq_cand : Monotone (fun q ↦ candidateEnergy cov⁻¹ r (seq q)) := by
    intro q₁ q₂ hle
    dsimp only
    rw [candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₁),
      candidateEnergy_eq_zero_add_quadMetric hQ r (seq q₂)]
    linarith [hseq_quad hle]
  refine ⟨hseq_bij, hseq_quad, hseq_cand, fun q₁ q₂ hle ↦ ?_⟩
  dsimp only
  have hK : 0 < (2 * Real.pi) ^ (-(n : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.rpow_pos_of_pos hcov.det_pos _)
  rw [multivariateGaussianPDFReal_eq_scale_mul_exp cov _ r,
    multivariateGaussianPDFReal_eq_scale_mul_exp cov _ r,
    ← bpskNoiseEffect_def, ← bpskNoiseEffect_def,
    ← candidateEnergy_eq_quadEnergy, ← candidateEnergy_eq_quadEnergy,
    mul_le_mul_iff_right₀ hK, Real.exp_le_exp, neg_le_neg_iff]
  exact hseq_cand hle

end PairwiseEnergyAndLayeredDAG

section BandedSpecializationAndAccounting

/-- Banded bag `ℬ_t = {max(0, t - ν), ..., t}` for a precision matrix of half-bandwidth `ν`. -/
def bandedBag (n ν : ℕ) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦ (t : ℕ) - ν ≤ (k : ℕ) ∧ (k : ℕ) ≤ (t : ℕ)

/-- Definitional unfolding lemma for `bandedBag`. -/
theorem bandedBag_def (n ν : ℕ) (t : Fin n) :
    bandedBag n ν t =
      Finset.univ.filter fun k : Fin n ↦ (t : ℕ) - ν ≤ (k : ℕ) ∧ (k : ℕ) ≤ (t : ℕ) := by rfl

@[simp]
theorem mem_bandedBag {n ν : ℕ} {t k : Fin n} :
    k ∈ bandedBag n ν t ↔ (t : ℕ) - ν ≤ (k : ℕ) ∧ (k : ℕ) ≤ (t : ℕ) := by
  simp [bandedBag_def]

theorem self_mem_bandedBag {n : ℕ} (ν : ℕ) (t : Fin n) : t ∈ bandedBag n ν t := by
  rw [mem_bandedBag]; omega

/-- Consecutive-bag interval property for banded bags: vertex `i` belongs to `bandedBag n ν t` if
and only if `i ≤ t` and `(t : ℕ) ≤ min (n - 1) ((i : ℕ) + ν)`. -/
theorem mem_bandedBag_iff_consecutive {n ν : ℕ} (i t : Fin n) :
    i ∈ bandedBag n ν t ↔ i ≤ t ∧ (t : ℕ) ≤ min (n - 1) ((i : ℕ) + ν) := by
  rw [mem_bandedBag, Fin.le_def]
  have ht : (t : ℕ) < n := t.isLt
  omega

/-- Exact cardinality `min (t + 1) (ν + 1)` of `bandedBag n ν t`. -/
theorem card_bandedBag (n ν : ℕ) (t : Fin n) :
    (bandedBag n ν t).card = min ((t : ℕ) + 1) (ν + 1) := by
  rw [← Finset.card_range (min ((t : ℕ) + 1) (ν + 1))]
  apply Finset.card_bij (fun (k : Fin n) _ ↦ (t : ℕ) - (k : ℕ))
  · intro k hk; rw [mem_bandedBag] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_bandedBag] at hk₁ hk₂; exact Fin.ext (by omega)
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨⟨(t : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, ?_, ?_⟩
    · rw [mem_bandedBag]; dsimp only; omega
    · dsimp only; omega

/-- Every banded bag has cardinality at most `ν + 1`. -/
theorem card_bandedBag_le (n ν : ℕ) (t : Fin n) : (bandedBag n ν t).card ≤ ν + 1 := by
  rw [card_bandedBag]; exact Nat.min_le_right _ _

/-- For `1 ≤ n` and `Matrix.HasBandwidth Q ν`, the banded bags
`(bandedBag n ν t)_{t : Fin n}` form a path decomposition of `precisionGraph Q`. -/
theorem isPathDecomposition_bandedBag {n ν : ℕ} (hn : 1 ≤ n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hBW : Matrix.HasBandwidth Q ν) :
    (precisionGraph Q).IsPathDecomposition
      (fun t : Fin n ↦ (bandedBag n ν t : Set (Fin n))) := by
  rw [SimpleGraph.isPathDecomposition_iff]
  refine ⟨hn, ?_, ?_, ?_⟩
  · ext k
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨k, self_mem_bandedBag ν k⟩
  · intro i j hadj
    have hdist : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ν := by
      by_contra hgt; push Not at hgt
      have hgt' : ν < Int.natAbs ((j : ℤ) - (i : ℤ)) := by omega
      have hQij : Q i j = 0 := (Matrix.hasBandwidth_def Q ν).mp hBW i j hgt
      have hQji : Q j i = 0 := (Matrix.hasBandwidth_def Q ν).mp hBW j i hgt'
      rcases (precisionGraph_adj_def Q i j).mp hadj with ⟨_, hne | hne⟩
      · exact hne hQij
      · exact hne hQji
    refine ⟨max i j, ?_, ?_⟩
    · simp only [Finset.mem_coe, mem_bandedBag]
      have hmax : ((max i j : Fin n) : ℕ) = max (i : ℕ) (j : ℕ) := rfl
      rw [hmax]; omega
    · simp only [Finset.mem_coe, mem_bandedBag]
      have hmax : ((max i j : Fin n) : ℕ) = max (i : ℕ) (j : ℕ) := rfl
      rw [hmax]; omega
  · intro t₁ t₂ t₃ h₁₂ h₂₃ k ⟨hk₁, hk₃⟩
    simp only [Finset.mem_coe, mem_bandedBag] at hk₁ hk₃ ⊢
    have h₁₂' : (t₁ : ℕ) ≤ (t₂ : ℕ) := Fin.le_def.mp h₁₂
    have h₂₃' : (t₂ : ℕ) ≤ (t₃ : ℕ) := Fin.le_def.mp h₂₃
    omega

/-- For `1 ≤ n` and `Matrix.HasBandwidth Q ν`, the banded bags form a path decomposition of
`precisionGraph Q` of width at most `ν`. -/
theorem isPathDecompositionOfWidthLe_bandedBag {n ν : ℕ} (hn : 1 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hBW : Matrix.HasBandwidth Q ν) :
    (precisionGraph Q).IsPathDecompositionOfWidthLe
      (fun t : Fin n ↦ (bandedBag n ν t : Set (Fin n))) ν := by
  rw [SimpleGraph.isPathDecompositionOfWidthLe_iff]
  refine ⟨isPathDecomposition_bandedBag hn hBW, fun t ↦ ⟨(bandedBag n ν t).finite_toSet, ?_⟩⟩
  rw [Set.ncard_coe_finset]; exact card_bandedBag_le n ν t

/-- If `Q` has half-bandwidth at most `ν`, then `(precisionGraph Q).pathwidth ≤ ν`. -/
theorem pathwidth_precisionGraph_le_of_hasHalfBandwidth {n ν : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hBW : Matrix.HasBandwidth Q ν) :
    (precisionGraph Q).pathwidth ≤ ν := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hle := (precisionGraph Q).pathwidth_le_natCard_sub_one
    simp at hle; omega
  · exact SimpleGraph.pathwidth_le_iff.mpr
      ⟨n, fun t ↦ (bandedBag n ν t : Set (Fin n)), isPathDecompositionOfWidthLe_bandedBag hn hBW⟩

/-- Separator `𝒮_t = ℬ_t ∩ ℬ_{t + 1}` between consecutive banded bags. -/
def bandedSeparator (n ν : ℕ) (t : Fin n) (ht : (t : ℕ) + 1 < n) : Finset (Fin n) :=
  bandedBag n ν t ∩ bandedBag n ν ⟨(t : ℕ) + 1, ht⟩

/-- Definitional unfolding lemma for `bandedSeparator`. -/
theorem bandedSeparator_def (n ν : ℕ) (t : Fin n) (ht : (t : ℕ) + 1 < n) :
    bandedSeparator n ν t ht = bandedBag n ν t ∩ bandedBag n ν ⟨(t : ℕ) + 1, ht⟩ := by rfl

@[simp]
theorem mem_bandedSeparator {n ν : ℕ} {t : Fin n} {ht : (t : ℕ) + 1 < n} {k : Fin n} :
    k ∈ bandedSeparator n ν t ht ↔ ((t : ℕ) + 1) - ν ≤ (k : ℕ) ∧ (k : ℕ) ≤ (t : ℕ) := by
  rw [bandedSeparator_def, Finset.mem_inter, mem_bandedBag, mem_bandedBag]
  dsimp only; omega

/-- For `ν = 0`, every banded separator is empty. -/
@[simp]
theorem bandedSeparator_zero {n : ℕ} (t : Fin n) (ht : (t : ℕ) + 1 < n) :
    bandedSeparator n 0 t ht = ∅ := by
  ext k; rw [mem_bandedSeparator]
  simp only [Finset.notMem_empty, iff_false]; omega

/-- Exact cardinality `min (t + 1) ν` of `bandedSeparator n ν t ht`. -/
theorem card_bandedSeparator (n ν : ℕ) (t : Fin n) (ht : (t : ℕ) + 1 < n) :
    (bandedSeparator n ν t ht).card = min ((t : ℕ) + 1) ν := by
  rw [← Finset.card_range (min ((t : ℕ) + 1) ν)]
  apply Finset.card_bij (fun (k : Fin n) _ ↦ (t : ℕ) - (k : ℕ))
  · intro k hk; rw [mem_bandedSeparator] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ heq; rw [mem_bandedSeparator] at hk₁ hk₂; exact Fin.ext (by omega)
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨⟨(t : ℕ) - d, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩, ?_, ?_⟩
    · rw [mem_bandedSeparator]; dsimp only; omega
    · dsimp only; omega

/-- Every banded separator has cardinality at most `ν`. -/
theorem card_bandedSeparator_le (n ν : ℕ) (t : Fin n) (ht : (t : ℕ) + 1 < n) :
    (bandedSeparator n ν t ht).card ≤ ν := by
  rw [card_bandedSeparator]; exact Nat.min_le_right _ _

/-- Restriction of a local bag assignment `a : BagState s` to a sub-bag `u ⊆ s`. -/
def bagRestrictSubset {V : Type*} {s u : Finset V} (h : u ⊆ s) (a : BagState s) : BagState u :=
  fun v ↦ a ⟨v.1, h v.2⟩

/-- Definitional unfolding lemma for `bagRestrictSubset`. -/
theorem bagRestrictSubset_def {V : Type*} {s u : Finset V} (h : u ⊆ s) :
    bagRestrictSubset h = fun (a : BagState s) (v : ↥u) ↦ a ⟨v.1, h v.2⟩ := by rfl

@[simp]
theorem bagRestrictSubset_apply {V : Type*} {s u : Finset V} (h : u ⊆ s) (a : BagState s)
    (v : ↥u) : bagRestrictSubset h a v = a ⟨v.1, h v.2⟩ := by rfl

/-- Separator-grouping characterization: two local bag assignments `a : BagState s` and
`b : BagState t` are compatible if and only if their restrictions to the separator `s ∩ t`
coincide. -/
theorem bagCompatible_iff_restrict_inter_eq {V : Type*} [DecidableEq V] {s t : Finset V}
    (a : BagState s) (b : BagState t) :
    BagCompatible a b ↔
      bagRestrictSubset Finset.inter_subset_left a =
        bagRestrictSubset Finset.inter_subset_right b := by
  rw [bagCompatible_iff]
  refine ⟨fun h ↦ ?_, fun h v hvs hvt ↦ ?_⟩
  · ext ⟨v, hv⟩
    obtain ⟨hvs, hvt⟩ := Finset.mem_inter.mp hv
    exact h v hvs hvt
  · exact congrFun h ⟨v, Finset.mem_inter.mpr ⟨hvs, hvt⟩⟩

/-- Explicit bijection between compatible bag-state pairs `(a, b)` on `(s, t)` and binary
assignments `BagState (s ∪ t)` on the union `s ∪ t`. -/
def compatiblePairEquiv {V : Type*} [DecidableEq V] (s t : Finset V) :
    {p : BagState s × BagState t // BagCompatible p.1 p.2} ≃ BagState (s ∪ t) where
  toFun p u :=
    if hus : u.1 ∈ s then p.1.1 ⟨u.1, hus⟩
    else p.1.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hus⟩
  invFun c :=
    ⟨(fun x ↦ c ⟨x.1, Finset.mem_union_left t x.2⟩,
      fun y ↦ c ⟨y.1, Finset.mem_union_right s y.2⟩),
      by rw [bagCompatible_iff]; intro _ _ _; rfl⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    ext x
    · dsimp only
      split_ifs with hxs
      · rfl
      · exact absurd x.2 hxs
    · dsimp only
      split_ifs with hxs
      · exact (bagCompatible_iff a b).mp hab x.1 hxs x.2
      · rfl
  right_inv c := by ext u; dsimp only; split_ifs <;> rfl

@[simp]
theorem compatiblePairEquiv_apply {V : Type*} [DecidableEq V] (s t : Finset V)
    (p : {p : BagState s × BagState t // BagCompatible p.1 p.2}) (u : ↥(s ∪ t)) :
    compatiblePairEquiv s t p u =
      if hus : u.1 ∈ s then p.1.1 ⟨u.1, hus⟩
      else p.1.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hus⟩ := by rfl

@[simp]
theorem compatiblePairEquiv_symm_fst {V : Type*} [DecidableEq V] (s t : Finset V)
    (c : BagState (s ∪ t)) (x : ↥s) :
    ((compatiblePairEquiv s t).symm c).1.1 x = c ⟨x.1, Finset.mem_union_left t x.2⟩ := by rfl

@[simp]
theorem compatiblePairEquiv_symm_snd {V : Type*} [DecidableEq V] (s t : Finset V)
    (c : BagState (s ∪ t)) (y : ↥t) :
    ((compatiblePairEquiv s t).symm c).1.2 y = c ⟨y.1, Finset.mem_union_right s y.2⟩ := by rfl

/-- Exact transition count between consecutive bags `s` and `t`: the number of compatible state
pairs equals `2 ^ (s ∪ t).card`. -/
theorem card_compatiblePairs {V : Type*} [DecidableEq V] (s t : Finset V) :
    Fintype.card {p : BagState s × BagState t // BagCompatible p.1 p.2} =
      2 ^ (s ∪ t).card := by
  rw [Fintype.card_congr (compatiblePairEquiv s t), card_bagState]

/-- If both bags `s` and `t` have cardinality at most `w + 1`, then there are at most
`2 ^ (2 * (w + 1))` compatible transitions between them. -/
theorem card_compatiblePairs_le_of_card_le {V : Type*} [DecidableEq V] {s t : Finset V} {w : ℕ}
    (hs : s.card ≤ w + 1) (ht : t.card ≤ w + 1) :
    Fintype.card {p : BagState s × BagState t // BagCompatible p.1 p.2} ≤
      2 ^ (2 * (w + 1)) := by
  rw [card_compatiblePairs]
  have hunion : (s ∪ t).card ≤ 2 * (w + 1) := by have := Finset.card_union_le s t; omega
  exact Nat.pow_le_pow_right (by omega) hunion

/-- In any width-`≤ w` path decomposition, every consecutive layer pair has at most
`2 ^ (2 * (w + 1))` compatible transitions. -/
theorem card_compatiblePairs_le_of_isPathDecompositionOfWidthLe {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {m w : ℕ} {X : Fin m → Finset V}
    (hX : G.IsPathDecompositionOfWidthLe (fun t ↦ (X t : Set V)) w)
    (t : Fin m) (ht : (t : ℕ) + 1 < m) :
    Fintype.card
      {p : BagState (X t) × BagState (X ⟨(t : ℕ) + 1, ht⟩) // BagCompatible p.1 p.2} ≤
      2 ^ (2 * (w + 1)) := by
  have hs : (X t).card ≤ w + 1 := by
    have h := (hX.2 t).2; rwa [Set.ncard_coe_finset] at h
  have ht' : (X ⟨(t : ℕ) + 1, ht⟩).card ≤ w + 1 := by
    have h := (hX.2 ⟨(t : ℕ) + 1, ht⟩).2; rwa [Set.ncard_coe_finset] at h
  exact card_compatiblePairs_le_of_card_le hs ht'

/-- Explicit bijection between outgoing compatible next-bag states from
`a : BagState (bandedBag n ν t)` and the newly introduced bit `ZMod 2` at coordinate `t + 1`. -/
def outgoingBandedBagEquiv {n ν : ℕ} (t : Fin n) (ht : (t : ℕ) + 1 < n)
    (a : BagState (bandedBag n ν t)) :
    {b : BagState (bandedBag n ν ⟨(t : ℕ) + 1, ht⟩) // BagCompatible a b} ≃ ZMod 2 where
  toFun b := b.1 ⟨⟨(t : ℕ) + 1, ht⟩, self_mem_bandedBag ν ⟨(t : ℕ) + 1, ht⟩⟩
  invFun bit :=
    ⟨fun x ↦ if hx : x.1 ∈ bandedBag n ν t then a ⟨x.1, hx⟩ else bit,
      by rw [bagCompatible_iff]; intro v hvt _; simp [hvt]⟩
  left_inv := by
    rintro ⟨b, hab⟩
    apply Subtype.ext
    ext ⟨x, hx'⟩
    dsimp only
    split_ifs with hx
    · exact (bagCompatible_iff a b).mp hab x hx hx'
    · rw [mem_bandedBag] at hx' hx
      dsimp only at hx'
      have hxeq : x = ⟨(t : ℕ) + 1, ht⟩ := Fin.ext (by dsimp only; omega)
      subst hxeq; rfl
  right_inv bit := by
    dsimp only
    have hnot : (⟨(t : ℕ) + 1, ht⟩ : Fin n) ∉ bandedBag n ν t := by
      rw [mem_bandedBag]; dsimp only; omega
    simp [hnot]

@[simp]
theorem outgoingBandedBagEquiv_apply {n ν : ℕ} (t : Fin n) (ht : (t : ℕ) + 1 < n)
    (a : BagState (bandedBag n ν t))
    (b : {b : BagState (bandedBag n ν ⟨(t : ℕ) + 1, ht⟩) // BagCompatible a b}) :
    outgoingBandedBagEquiv t ht a b =
      b.1 ⟨⟨(t : ℕ) + 1, ht⟩, self_mem_bandedBag ν ⟨(t : ℕ) + 1, ht⟩⟩ := by rfl

/-- In the banded bag decomposition, every nonterminal bag-assignment state `a` has exactly `2`
outgoing compatible transitions to the next layer. -/
theorem card_outgoing_bandedBag_eq_two {n ν : ℕ} (t : Fin n) (ht : (t : ℕ) + 1 < n)
    (a : BagState (bandedBag n ν t)) :
    Fintype.card
      {b : BagState (bandedBag n ν ⟨(t : ℕ) + 1, ht⟩) // BagCompatible a b} = 2 := by
  rw [Fintype.card_congr (outgoingBandedBagEquiv t ht a), ZMod.card 2]

end BandedSpecializationAndAccounting

section NonbandedAndBenchmarkWitnesses

/-- Concrete `4 × 4` symmetric positive-definite precision matrix on `Fin 4` obtained by permuting
the path `0 — 3 — 2 — 1` via `Equiv.swap 1 3`, so coordinate half-bandwidth is `3` (`> 1`) while
graph pathwidth equals `1`. -/
def permutedChainPrecision : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
            (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
            (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
    else 0

/-- Definitional unfolding lemma for `permutedChainPrecision`. -/
theorem permutedChainPrecision_def :
    permutedChainPrecision = Matrix.of fun i j : Fin 4 ↦
      if i = j then (3 : ℝ)
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
              (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
              (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
      else 0 := by rfl

@[simp]
theorem permutedChainPrecision_apply (i j : Fin 4) :
    permutedChainPrecision i j =
      if i = j then 3
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
              (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
              (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then -1
      else 0 := by rfl

/-- Symmetry of `permutedChainPrecision`. -/
theorem permutedChainPrecision_isSymm : permutedChainPrecision.IsSymm := by
  ext i j
  fin_cases i <;> (fin_cases j <;> simp [permutedChainPrecision_apply])

/-- Positive definiteness of `permutedChainPrecision`. -/
theorem permutedChainPrecision_posDef : permutedChainPrecision.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos permutedChainPrecision_isSymm fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ permutedChainPrecision *ᵥ x =
      2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
        (x 0 - x 3) ^ 2 + (x 3 - x 2) ^ 2 + (x 2 - x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      permutedChainPrecision_apply]
    norm_num
    ring
  rw [hquad]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h; push Not at h
    apply hx; ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  rcases hne with h0 | h1 | h2 | h3
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity
  · have hpos : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2; positivity
  · have hpos : 0 < x 3 ^ 2 := sq_pos_of_ne_zero h3; positivity

private def permutedChainGraph : SimpleGraph (Fin 4) where
  Adj i j :=
    (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
    (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
    (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)
  symm := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

private instance instDecidableRelPermutedChainGraphAdj : DecidableRel permutedChainGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
     (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
     (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

private theorem precisionGraph_permutedChainPrecision_eq :
    precisionGraph permutedChainPrecision = permutedChainGraph := by
  ext i j
  rw [precisionGraph_adj_iff permutedChainPrecision_isSymm]
  fin_cases i <;> fin_cases j <;> simp [permutedChainGraph, permutedChainPrecision_apply]

private theorem frontierWidth_congr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) (π : Equiv.Perm (Fin n)) :
    frontierWidth G₁ π = frontierWidth G₂ π := by
  subst hG; congr!

/-- Non-vacuity witness for non-banded low-pathwidth enumeration: `permutedChainPrecision` is
symmetric positive definite, does not have half-bandwidth `2` (`|0 - 3| = 3`), has suboptimal
coordinate-order frontier width `2`, achieves optimal frontier width `1` under `Equiv.swap 1 3`,
satisfies `(precisionGraph permutedChainPrecision).pathwidth = 1`, and satisfies exact path-cost
equality with `≤ 4` bag states per layer. -/
theorem nonbanded_pathwidth_witness :
    permutedChainPrecision.PosDef ∧
      ¬ Matrix.HasBandwidth permutedChainPrecision 2 ∧
      frontierWidth (precisionGraph permutedChainPrecision) 1 = 2 ∧
      frontierWidth (precisionGraph permutedChainPrecision) (Equiv.swap 1 3) = 1 ∧
      (precisionGraph permutedChainPrecision).pathwidth = 1 ∧
      ∀ (r : EuclideanSpace ℝ (Fin 4)) (z : Fin 4 → ZMod 2),
        let X := frontierBag (precisionGraph permutedChainPrecision) (Equiv.swap 1 3)
        let hX := isPathDecomposition_frontierBag
          (precisionGraph permutedChainPrecision) (Equiv.swap 1 3) (by omega)
        (∀ t : Fin 4, Fintype.card (BagState (X t)) ≤ 4) ∧
          pathDecompPathCost hX
            (fun i b ↦ unaryCoeff permutedChainPrecision r i * bitToReal b)
            (fun i j bi bj ↦
              pairwiseCoeff permutedChainPrecision r i j * bitToReal bi * bitToReal bj)
            (fun i j bi bj ↦ by
              rw [pairwiseCoeff_symm permutedChainPrecision_isSymm r j i]; ring)
            ((pathDecompPathEquiv hX).symm z) =
          quadMetric permutedChainPrecision r z := by
  have hfw_id : frontierWidth (precisionGraph permutedChainPrecision) 1 = 2 := by
    rw [frontierWidth_congr precisionGraph_permutedChainPrecision_eq]; decide
  have hfw_swap : frontierWidth (precisionGraph permutedChainPrecision) (Equiv.swap 1 3) = 1 := by
    rw [frontierWidth_congr precisionGraph_permutedChainPrecision_eq]; decide
  have hpw : (precisionGraph permutedChainPrecision).pathwidth = 1 := by
    apply le_antisymm
    · rw [← hfw_swap]
      exact pathwidth_le_frontierWidth (precisionGraph permutedChainPrecision) (Equiv.swap 1 3)
    · by_contra hlt
      have h0 : (precisionGraph permutedChainPrecision).pathwidth = 0 := by omega
      have hbot := SimpleGraph.pathwidth_eq_zero_iff.mp h0
      have hadj : (precisionGraph permutedChainPrecision).Adj 0 3 := by
        rw [precisionGraph_permutedChainPrecision_eq]; decide
      rw [hbot] at hadj; exact hadj
  refine ⟨permutedChainPrecision_posDef, ?_, hfw_id, hfw_swap, hpw, fun r z ↦ ?_⟩
  · intro hBW
    have h03 : permutedChainPrecision 0 3 = 0 :=
      (Matrix.hasBandwidth_def permutedChainPrecision 2).mp hBW 0 3 (by decide)
    simp [permutedChainPrecision_apply] at h03
  · dsimp only
    let hX := isPathDecomposition_frontierBag
      (precisionGraph permutedChainPrecision) (Equiv.swap 1 3) (by omega)
    have hPDW := isPathDecompositionOfWidthLe_frontierBag
      (precisionGraph permutedChainPrecision) (Equiv.swap 1 3) (by omega)
    rw [hfw_swap] at hPDW
    refine ⟨fun t ↦ card_bagState_le_of_isPathDecompositionOfWidthLe hPDW t, ?_⟩
    have hcost := pathDecompPathCost_precisionGraph_eq_quadMetric
      permutedChainPrecision_isSymm r hX ((pathDecompPathEquiv hX).symm z)
    rwa [Equiv.apply_symm_apply] at hcost

/-- Non-vacuity witness on `benchmarkPrecision` (`2 × 2` tridiagonal matrix): banded bags with
`ν = 1` give a width-`1` path decomposition, `(precisionGraph benchmarkPrecision).pathwidth = 1`,
every nonterminal state has `2` outgoing transitions, and the layered path cost equals
`quadMetric benchmarkPrecision r z`. -/
theorem benchmarkPrecision_pathwidth_witness (r : EuclideanSpace ℝ (Fin 2))
    (z : Fin 2 → ZMod 2) :
    (precisionGraph benchmarkPrecision).pathwidth = 1 ∧
      (∀ a : BagState (bandedBag 2 1 0),
        Fintype.card {b : BagState (bandedBag 2 1 ⟨1, by omega⟩) // BagCompatible a b} = 2) ∧
      let hBW : Matrix.HasBandwidth benchmarkPrecision 1 := benchmark_witness.2.2.1
      let hX := isPathDecomposition_bandedBag (by omega) hBW
      pathDecompPathCost hX
        (fun i b ↦ unaryCoeff benchmarkPrecision r i * bitToReal b)
        (fun i j bi bj ↦ pairwiseCoeff benchmarkPrecision r i j * bitToReal bi * bitToReal bj)
        (fun i j bi bj ↦ by rw [pairwiseCoeff_symm benchmarkPrecision_isSymm r j i]; ring)
        ((pathDecompPathEquiv hX).symm z) =
      quadMetric benchmarkPrecision r z := by
  have hBW : Matrix.HasBandwidth benchmarkPrecision 1 := benchmark_witness.2.2.1
  refine ⟨?_, fun a ↦ card_outgoing_bandedBag_eq_two 0 (by omega) a, ?_⟩
  · apply le_antisymm (pathwidth_precisionGraph_le_of_hasHalfBandwidth hBW)
    by_contra hlt
    have h0 : (precisionGraph benchmarkPrecision).pathwidth = 0 := by omega
    have hbot := SimpleGraph.pathwidth_eq_zero_iff.mp h0
    have hadj := benchmark_witness.2.1
    rw [hbot] at hadj; exact hadj
  · dsimp only
    let hX := isPathDecomposition_bandedBag (by omega) hBW
    have hcost := pathDecompPathCost_precisionGraph_eq_quadMetric
      benchmarkPrecision_isSymm r hX ((pathDecompPathEquiv hX).symm z)
    rwa [Equiv.apply_symm_apply] at hcost

end NonbandedAndBenchmarkWitnesses

end Papers.arxiv_2607_28363
