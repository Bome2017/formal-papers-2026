module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Prabha, B. Sandhiya, Paul Manuel, "The
   Edge Geodesic Transversal Problem", arXiv:2610.36821, https://arxiv.org/abs/2610.36821.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_36821/README.md.
-/

public import Papers.arxiv_2610_36821.Defs
public import Papers.arxiv_2610_36821.Families
public import Papers.arxiv_2610_36821.HypercubePacking

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Edge Geodesic Transversal Numbers of Standard Graph Families and Hypercubes

This module evaluates the edge geodesic transversal number $\mathrm{gt}_e(G)$, minimum edge
geodesic transversal sets ($\mathrm{gt}_e$-sets), and edge geodesic packing numbers for the
standard graph families and the $r$-dimensional binary hypercube studied in R. Prabha,
B. Sandhiya, and Paul Manuel, *The Edge Geodesic Transversal Problem*, `arXiv:2610.36821v1`, in
standard Lean axioms:

1. **Path graphs (`SimpleGraph.pathGraph n`, $P_n$)**: every single edge of $P_n$ is a
   $\mathrm{gt}_e$-set (`isEdgeGeodesicTransversal_pathGraph_singleton`,
   `isEdgeGeodesicTransversalSet_pathGraph_singleton`), $\mathrm{gt}_e(P_n) = 1$ for $n \ge 2$
   (`edgeGeodesicTransversalNum_pathGraph`), and the degenerate boundary value
   $\mathrm{gt}_e(P_1) = 0 \ne 1$ (`edgeGeodesicTransversalNum_pathGraph_one`,
   `edgeGeodesicTransversalNum_pathGraph_one_ne_one`).
2. **Cycle graphs (`SimpleGraph.cycleGraph n`, $C_n$ for $n \ge 3$)**: equivalence between edge
   geodesic transversals and hitting sets for contiguous half-cycle edge arcs
   (`isEdgeGeodesicTransversal_cycleGraph_iff`), $\mathrm{gt}_e(C_n) = 2$ for even $n \ge 3$
   (`edgeGeodesicTransversalNum_cycleGraph_of_even`), $\mathrm{gt}_e(C_n) = 3$ for odd $n \ge 3$
   (`edgeGeodesicTransversalNum_cycleGraph_of_odd`), the unified piecewise formula
   `edgeGeodesicTransversalNum_cycleGraph`, and explicit minimum $\mathrm{gt}_e$-set witnesses
   (`cycleEvenTransversalSet`, `cycleOddTransversalSet`,
   `exists_isEdgeGeodesicTransversalSet_cycleGraph`).
3. **Complete graphs (`⊤ : SimpleGraph V` and `⊤ : SimpleGraph (Fin n)`, $K_n$)**: characterization
   of edge geodesic transversals (`isEdgeGeodesicTransversal_top_iff`), unconditional exact
   evaluation $\mathrm{gt}_e(K_n) = n(n - 1)/2$ for every $n \in \mathbb{N}$
   (`edgeGeodesicTransversalNum_top_fin`), and $\mathrm{gt}_e$-set uniqueness for $n \ge 2$
   (`isEdgeGeodesicTransversalSet_top_fin_iff`).
4. **Star graphs (`SimpleGraph.starGraph (0 : Fin (n + 1))` and
   `completeBipartiteGraph (Fin 1) (Fin n)`, $K_{1,n}$)**: exact evaluations
   $\mathrm{gt}_e(K_{1,n}) = n - 1$ for $n \ge 2$ (`edgeGeodesicTransversalNum_starGraph_fin`,
   `edgeGeodesicTransversalNum_completeBipartiteGraph_one`), classification of $\mathrm{gt}_e$-sets
   as single-edge deletions (`isEdgeGeodesicTransversalSet_starGraph_fin_iff`), boundary evaluation
   $\mathrm{gt}_e(K_{1,1}) = 1$ at $n = 1$ (`edgeGeodesicTransversalNum_starGraph_fin_one`), and
   comparison with $\mathrm{gt}(K_{1,n}) = 1$.
5. **Hypercube graphs (`SimpleGraph.hypercubeGraph r`, $Q_r$)**: identification of
   `hypercubeCoordZeroCut r` as a two-component edge cut (`coe_hypercubeCoordZeroCut_eq_edgeCut`,
   `isEdgeCut_hypercubeCoordZeroCut`,
   `hasTwoConnectedComponents_deleteEdges_hypercubeCoordZeroCut`), edge geodesic packing proofs
   (`isEdgeGeodesicPacking_evenParityHypercubePacking`, `isEdgeGeodesicPacking_fig2Q3Packing`,
   `edgeGeodesicPackingNum_hypercubeGraph`), and exact deduction of
   $\mathrm{gt}_e(Q_r) = 2^{r - 1}$ for $r \ge 1$ (`edgeGeodesicTransversalNum_hypercubeGraph`,
   `isEdgeGeodesicTransversalSet_hypercubeCoordZeroCut`) from the edge-cut transversal theorem.

## Main declarations

* **Path graphs**: `Papers.arxiv_2610_36821.isEdgeGeodesicTransversal_pathGraph_singleton`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathGraph`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversalSet_pathGraph_singleton`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathGraph_one`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_pathGraph_one_ne_one`.
* **Cycle graphs**: `Papers.arxiv_2610_36821.isEdgeGeodesicTransversal_cycleGraph_iff`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_cycleGraph_of_even`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_cycleGraph_of_odd`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_cycleGraph`,
  `Papers.arxiv_2610_36821.exists_isEdgeGeodesicTransversalSet_cycleGraph`.
* **Complete graphs**: `Papers.arxiv_2610_36821.isEdgeGeodesicTransversal_top_iff`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_top_fin`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversalSet_top_fin_iff`.
* **Star graphs**: `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_starGraph_fin`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_completeBipartiteGraph_one`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_starGraph_fin_one`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_completeBipartiteGraph_one_one`,
  `Papers.arxiv_2610_36821.starGraph_geodesicTransversalNum_vs_edgeGeodesicTransversalNum`.
* **Hypercubes**: `Papers.arxiv_2610_36821.coe_hypercubeCoordZeroCut_eq_edgeCut`,
  `Papers.arxiv_2610_36821.isEdgeCut_hypercubeCoordZeroCut`,
  `Papers.arxiv_2610_36821.hasTwoConnectedComponents_deleteEdges_hypercubeCoordZeroCut`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicPacking_evenParityHypercubePacking`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicPacking_fig2Q3Packing`,
  `Papers.arxiv_2610_36821.edgeGeodesicPackingNum_hypercubeGraph`,
  `Papers.arxiv_2610_36821.edgeGeodesicTransversalNum_hypercubeGraph`,
  `Papers.arxiv_2610_36821.isEdgeGeodesicTransversalSet_hypercubeCoordZeroCut`.

## Source correspondence

* Section 3, opening paragraph and Observation 1 (`main.tex` lines 96, 113–125):
  * $P_n$ (`main.tex` lines 96, 116): `isEdgeGeodesicTransversal_pathGraph_singleton`,
    `isEdgeGeodesicTransversalSet_pathGraph_singleton`, `edgeGeodesicTransversalNum_pathGraph`.
  * $C_n$ (`main.tex` lines 117–120): `edgeGeodesicTransversalNum_cycleGraph_of_even`,
    `edgeGeodesicTransversalNum_cycleGraph_of_odd`, `edgeGeodesicTransversalNum_cycleGraph`.
  * $K_n$ (`main.tex` lines 96, 121): `isEdgeGeodesicTransversal_top_iff`,
    `edgeGeodesicTransversalNum_top_fin`.
  * $K_{1,n}$ (`main.tex` line 122): `edgeGeodesicTransversalNum_starGraph_fin`,
    `edgeGeodesicTransversalNum_completeBipartiteGraph_one`.
* Section 4, Corollary 1 (`main.tex` lines 157–291):
  `coe_hypercubeCoordZeroCut_eq_edgeCut`, `isEdgeCut_hypercubeCoordZeroCut`,
  `hasTwoConnectedComponents_deleteEdges_hypercubeCoordZeroCut`,
  `isEdgeGeodesicPacking_evenParityHypercubePacking`, `isEdgeGeodesicPacking_fig2Q3Packing`,
  `edgeGeodesicPackingNum_hypercubeGraph`, `edgeGeodesicTransversalNum_hypercubeGraph`,
  `isEdgeGeodesicTransversalSet_hypercubeCoordZeroCut`.

## Formalization Notes

* In `arXiv:2610.36821` (`arXiv:2610.36821v1`), Observation 1, item 4 (`main.tex` line 122) writes
  $gt(K_{1,n}) = n - 1$ without the subscript $e$; for every $n$, $\mathrm{gt}(K_{1,n}) = 1$
  (`geodesicTransversalNum_starGraph_fin_four_ne` at $n = 3$), whereas
  $\mathrm{gt}_e(K_{1,n}) = n - 1$ holds under the standard nondegeneracy threshold $n \ge 2$
  (`edgeGeodesicTransversalNum_starGraph_fin`, and $n \ge 2$ is likewise made explicit in
  `edgeGeodesicTransversalNum_pathGraph` for $P_n$).
* In `arXiv:2610.36821` (`arXiv:2610.36821v1`), Corollary 1 (`main.tex` line 158) writes
  $gt(Q_r) = 2^{r-1}$ in place of $gt_e(Q_r) = 2^{r-1}$ ($r \ge 1$);
  on $Q_3$, $\mathrm{gt}(Q_3) = 3 < 4 = \mathrm{gt}_e(Q_3)$
  (`geodesicTransversalNum_lt_edgeGeodesicTransversalNum_hypercubeGraph_three`).
-/

@[expose] public section

namespace Papers.arxiv_2610_36821

/-! ### 1. Path Graphs ($P_n$, `SimpleGraph.pathGraph n`) -/

section PathGraph

private lemma connected_pathGraph_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph n).Connected := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have h0u := (pathGraphSpanWalk n hn).reachable_of_mem_support
    (SimpleGraph.Walk.start_mem_support _) (mem_support_pathGraphSpanWalk hn u)
  have h0v := (pathGraphSpanWalk n hn).reachable_of_mem_support
    (SimpleGraph.Walk.start_mem_support _) (mem_support_pathGraphSpanWalk hn v)
  exact h0u.symm.trans h0v

private lemma two_le_of_mem_edgeSet_pathGraph {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.pathGraph n).edgeSet) : 2 ≤ n := by
  refine Sym2.ind (fun a b hab ↦ ?_) e he
  rw [SimpleGraph.mem_edgeSet] at hab
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab.ne
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- Every single edge of `SimpleGraph.pathGraph n` forms an edge geodesic transversal. -/
theorem isEdgeGeodesicTransversal_pathGraph_singleton {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.pathGraph n).edgeSet) :
    IsEdgeGeodesicTransversal (SimpleGraph.pathGraph n) {e} :=
  ⟨Set.singleton_subset_iff.mpr he,
    fun _ _ _ hp ↦ ⟨e, mem_edges_of_isMaximalGeodesic_pathGraph hp he, Set.mem_singleton e⟩⟩

/-- For `n ≥ 1`, a set `S` is an edge geodesic transversal of `SimpleGraph.pathGraph n` if and only
if `S` is a nonempty subset of `(SimpleGraph.pathGraph n).edgeSet`. -/
theorem isEdgeGeodesicTransversal_pathGraph_iff {n : ℕ} (hn : 1 ≤ n)
    (S : Set (Sym2 (Fin n))) :
    IsEdgeGeodesicTransversal (SimpleGraph.pathGraph n) S ↔
      S ⊆ (SimpleGraph.pathGraph n).edgeSet ∧ S.Nonempty := by
  refine ⟨fun ⟨hsub, hhit⟩ ↦ ⟨hsub, ?_⟩, fun ⟨hsub, ⟨e, heS⟩⟩ ↦ ?_⟩
  · obtain ⟨e, -, heS⟩ := hhit (pathGraphSpanWalk n hn) (isMaximalGeodesic_pathGraphSpanWalk n hn)
    exact ⟨e, heS⟩
  · exact (isEdgeGeodesicTransversal_pathGraph_singleton (hsub heS)).mono
      (Set.singleton_subset_iff.mpr heS) hsub

/-- For every `n ≥ 2`, the edge geodesic transversal number of `SimpleGraph.pathGraph n` equals
`1`. -/
theorem edgeGeodesicTransversalNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph n) = 1 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  let e₀ : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have he₀ : e₀ ∈ (SimpleGraph.pathGraph n).edgeSet := by
    rw [SimpleGraph.mem_edgeSet]; exact SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  refine le_antisymm ?_
    (one_le_edgeGeodesicTransversalNum (connected_pathGraph_of_one_le (by omega)))
  simpa using edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal
    (S := {e₀}) (by simpa using isEdgeGeodesicTransversal_pathGraph_singleton he₀)

/-- Every single edge of `SimpleGraph.pathGraph n` forms a minimum-cardinality edge geodesic
transversal set ($\mathrm{gt}_e$-set). -/
theorem isEdgeGeodesicTransversalSet_pathGraph_singleton {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (SimpleGraph.pathGraph n).edgeSet) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.pathGraph n) {e} := by
  have hn : 2 ≤ n := two_le_of_mem_edgeSet_pathGraph he
  exact ⟨by simpa using isEdgeGeodesicTransversal_pathGraph_singleton he,
    by simp [edgeGeodesicTransversalNum_pathGraph hn]⟩

/-- For `n ≥ 2`, a finite edge subset `S` is a $\mathrm{gt}_e$-set of `SimpleGraph.pathGraph n` if
and only if `S = {e}` for some edge `e ∈ (SimpleGraph.pathGraph n).edgeSet`. -/
theorem isEdgeGeodesicTransversalSet_pathGraph_iff {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Sym2 (Fin n))) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.pathGraph n) S ↔
      ∃ e ∈ (SimpleGraph.pathGraph n).edgeSet, S = {e} := by
  rw [isEdgeGeodesicTransversalSet_iff, edgeGeodesicTransversalNum_pathGraph hn]
  refine ⟨fun ⟨hS, hcard⟩ ↦ ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨e, hS.1 (by simp), rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨by simpa using isEdgeGeodesicTransversal_pathGraph_singleton he, rfl⟩

/-- On the empty path graph `SimpleGraph.pathGraph 0`, the edge geodesic transversal number is
`0`. -/
theorem edgeGeodesicTransversalNum_pathGraph_zero :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph 0) = 0 :=
  edgeGeodesicTransversalNum_of_subsingleton _

/-- On the single-vertex path graph `SimpleGraph.pathGraph 1` ($P_1$), which has no edges, the edge
geodesic transversal number is `0`. -/
theorem edgeGeodesicTransversalNum_pathGraph_one :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph 1) = 0 :=
  edgeGeodesicTransversalNum_of_subsingleton _

/-- Sharpness of `2 ≤ n` in `edgeGeodesicTransversalNum_pathGraph`: on $P_1$,
$\mathrm{gt}_e(P_1) \ne 1$. -/
theorem edgeGeodesicTransversalNum_pathGraph_one_ne_one :
    edgeGeodesicTransversalNum (SimpleGraph.pathGraph 1) ≠ 1 := by
  rw [edgeGeodesicTransversalNum_pathGraph_one]; decide

/-- For `n ≥ 2`, the edge geodesic packing number of `SimpleGraph.pathGraph n` equals `1`. -/
theorem edgeGeodesicPackingNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicPackingNum (SimpleGraph.pathGraph n) = 1 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconn := connected_pathGraph_of_one_le (n := n) (by omega)
  refine le_antisymm
    ((edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum hconn).trans_eq
      (edgeGeodesicTransversalNum_pathGraph hn)) ?_
  let w₀ : Σ u v : Fin n, (SimpleGraph.pathGraph n).Walk u v :=
    ⟨⟨0, by omega⟩, ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩, pathGraphSpanWalk n (by omega)⟩
  have hpack : IsEdgeGeodesicPacking (SimpleGraph.pathGraph n) (({w₀} : Finset _) : Set _) := by
    simpa [w₀] using isEdgeGeodesicPacking_singleton
      (isMaximalGeodesic_pathGraphSpanWalk n (by omega))
  simpa using card_le_edgeGeodesicPackingNum hconn hpack

end PathGraph

/-! ### 2. Cycle Graphs ($C_n$, `SimpleGraph.cycleGraph n` for `3 ≤ n`) -/

section CycleGraph

/-- For `n ≥ 3`, a set `S` hits all maximal geodesics of `SimpleGraph.cycleGraph n` if and only if
`S` meets every contiguous arc `cycleEdgeArc a (n / 2)` of `n / 2` cycle edges. -/
theorem isEdgeGeodesicHitting_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (S : Set (Sym2 (Fin n))) :
    IsEdgeGeodesicHitting (SimpleGraph.cycleGraph n) S ↔
      ∀ a : Fin n, ∃ e ∈ cycleEdgeArc a (n / 2), e ∈ S := by
  refine ⟨fun hS a ↦ ?_, fun hall u v p hp ↦ ?_⟩
  · obtain ⟨u, v, p, hp, harc⟩ := exists_isMaximalGeodesic_cycleGraph_arc_edges hn a
    obtain ⟨e, hep, heS⟩ := hS p hp
    exact ⟨e, harc ▸ List.mem_toFinset.mpr hep, heS⟩
  · obtain ⟨a, harc⟩ := exists_arc_edges_of_isMaximalGeodesic_cycleGraph hn hp
    obtain ⟨e, he_arc, heS⟩ := hall a
    exact ⟨e, List.mem_toFinset.mp (harc.symm ▸ he_arc), heS⟩

/-- For `n ≥ 3`, `S` is an edge geodesic transversal of `SimpleGraph.cycleGraph n` if and only if
`S ⊆ (SimpleGraph.cycleGraph n).edgeSet` and `S` meets `cycleEdgeArc a (n / 2)` for every
`a : Fin n`. -/
theorem isEdgeGeodesicTransversal_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (S : Set (Sym2 (Fin n))) :
    IsEdgeGeodesicTransversal (SimpleGraph.cycleGraph n) S ↔
      S ⊆ (SimpleGraph.cycleGraph n).edgeSet ∧
        ∀ a : Fin n, ∃ e ∈ cycleEdgeArc a (n / 2), e ∈ S :=
  and_congr_right fun _ ↦ isEdgeGeodesicHitting_cycleGraph_iff hn S

/-- For every even `n ≥ 3`, the edge geodesic transversal number of `SimpleGraph.cycleGraph n`
equals `2`. -/
theorem edgeGeodesicTransversalNum_cycleGraph_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph n) = 2 := by
  have hn4 : 4 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconn : (SimpleGraph.cycleGraph n).Connected := connected_cycleGraph_iff.mpr (by omega)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSsub, hScard, hShit⟩ :=
      exists_edgeFinset_card_two_hitting_cycleEdgeArc_of_even hn4 heven
    have htrans : IsEdgeGeodesicTransversal (SimpleGraph.cycleGraph n) (S : Set (Sym2 (Fin n))) :=
      (isEdgeGeodesicTransversal_cycleGraph_iff hn _).mpr
        ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hSsub he), hShit⟩
    exact (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans).trans_eq hScard
  · obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
    rw [← hTcard]
    by_contra hlt
    exact not_exists_card_lt_two_hitting_cycleEdgeArc hn (Nat.lt_of_not_ge hlt)
      ((isEdgeGeodesicTransversal_cycleGraph_iff hn _).mp hT).2

/-- For every odd `n ≥ 3`, the edge geodesic transversal number of `SimpleGraph.cycleGraph n`
equals `3`. -/
theorem edgeGeodesicTransversalNum_cycleGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph n) = 3 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconn : (SimpleGraph.cycleGraph n).Connected := connected_cycleGraph_iff.mpr (by omega)
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSsub, hScard, hShit⟩ :=
      exists_edgeFinset_card_three_hitting_cycleEdgeArc_of_odd hn hodd
    have htrans : IsEdgeGeodesicTransversal (SimpleGraph.cycleGraph n) (S : Set (Sym2 (Fin n))) :=
      (isEdgeGeodesicTransversal_cycleGraph_iff hn _).mpr
        ⟨fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hSsub he), hShit⟩
    exact (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans).trans_eq hScard
  · obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
    rw [← hTcard]
    by_contra hlt
    exact not_exists_card_lt_three_hitting_cycleEdgeArc_of_odd hn hodd (Nat.lt_of_not_ge hlt)
      ((isEdgeGeodesicTransversal_cycleGraph_iff hn _).mp hT).2

/-- For every `n ≥ 3`, the edge geodesic transversal number of `SimpleGraph.cycleGraph n` equals
`2` when `n` is even and `3` when `n` is odd. -/
theorem edgeGeodesicTransversalNum_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.cycleGraph n) = if Even n then 2 else 3 := by
  split_ifs with heven
  · exact edgeGeodesicTransversalNum_cycleGraph_of_even hn heven
  · exact edgeGeodesicTransversalNum_cycleGraph_of_odd hn (Nat.not_even_iff_odd.mp heven)

/-- Canonical two-edge antipodal transversal `{cycleEdge 0, cycleEdge (n / 2)}` of an even cycle
`SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
def cycleEvenTransversalSet {n : ℕ} (hn : 3 ≤ n) : Finset (Sym2 (Fin n)) :=
  {cycleEdge ⟨0, by omega⟩, cycleEdge ⟨n / 2, by omega⟩}

/-- Definitional expansion of `cycleEvenTransversalSet`. -/
theorem cycleEvenTransversalSet_def {n : ℕ} (hn : 3 ≤ n) :
    cycleEvenTransversalSet hn = {cycleEdge ⟨0, by omega⟩, cycleEdge ⟨n / 2, by omega⟩} := rfl

@[simp, grind =]
theorem mem_cycleEvenTransversalSet {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)} :
    e ∈ cycleEvenTransversalSet hn ↔
      e = cycleEdge ⟨0, by omega⟩ ∨ e = cycleEdge ⟨n / 2, by omega⟩ := by
  simp [cycleEvenTransversalSet]

/-- Canonical three-edge transversal `{cycleEdge 0, cycleEdge (n / 2), cycleEdge (n - 1)}` of an
odd cycle `SimpleGraph.cycleGraph n` (`3 ≤ n`). -/
def cycleOddTransversalSet {n : ℕ} (hn : 3 ≤ n) : Finset (Sym2 (Fin n)) :=
  {cycleEdge ⟨0, by omega⟩, cycleEdge ⟨n / 2, by omega⟩, cycleEdge ⟨n - 1, by omega⟩}

/-- Definitional expansion of `cycleOddTransversalSet`. -/
theorem cycleOddTransversalSet_def {n : ℕ} (hn : 3 ≤ n) :
    cycleOddTransversalSet hn =
      {cycleEdge ⟨0, by omega⟩, cycleEdge ⟨n / 2, by omega⟩, cycleEdge ⟨n - 1, by omega⟩} := rfl

@[simp, grind =]
theorem mem_cycleOddTransversalSet {n : ℕ} (hn : 3 ≤ n) {e : Sym2 (Fin n)} :
    e ∈ cycleOddTransversalSet hn ↔
      e = cycleEdge ⟨0, by omega⟩ ∨
        e = cycleEdge ⟨n / 2, by omega⟩ ∨
        e = cycleEdge ⟨n - 1, by omega⟩ := by
  simp [cycleOddTransversalSet]

/-- For even `n ≥ 3`, `cycleEvenTransversalSet hn` is a minimum-cardinality edge geodesic
transversal set ($\mathrm{gt}_e$-set) of `SimpleGraph.cycleGraph n`. -/
theorem isEdgeGeodesicTransversalSet_cycleEvenTransversalSet {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.cycleGraph n) (cycleEvenTransversalSet hn) := by
  obtain ⟨m, hm⟩ := id heven
  have h2m : n = 2 * m := by omega
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨n / 2, by omega⟩
  have hne : cycleEdge x₀ ≠ cycleEdge x₁ := fun h ↦ by
    have hx := cycleEdge_injective hn h
    simp only [x₀, x₁, Fin.ext_iff] at hx
    omega
  have hcard : (cycleEvenTransversalSet hn).card = 2 := Finset.card_pair hne
  rw [isEdgeGeodesicTransversalSet_iff, edgeGeodesicTransversalNum_cycleGraph_of_even hn heven,
    isEdgeGeodesicTransversal_cycleGraph_iff hn]
  refine ⟨⟨?_, fun a ↦ ?_⟩, hcard⟩
  · intro e he
    rw [Finset.mem_coe, mem_cycleEvenTransversalSet] at he
    rw [mem_edgeSet_cycleGraph_iff hn]
    exact he.elim (fun h ↦ ⟨x₀, h⟩) (fun h ↦ ⟨x₁, h⟩)
  · rcases eq_or_ne a.val 0 with ha0 | ha0
    · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨0, by omega, ?_⟩, by simp [x₀]⟩
      congr 1; ext; simp [x₀, ha0]
    · by_cases ham : a.val ≤ n / 2
      · refine ⟨cycleEdge x₁, mem_cycleEdgeArc.mpr ⟨n / 2 - a.val, by omega, ?_⟩, by simp [x₁]⟩
        congr 1; ext; simp only [x₁, cycleShift_def]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨n - a.val, by omega, ?_⟩, by simp [x₀]⟩
        congr 1; ext; simp only [x₀, cycleShift_def]
        have hsum : a.val + (n - a.val) = n := by omega
        rw [hsum, Nat.mod_self]

/-- For odd `n ≥ 3`, `cycleOddTransversalSet hn` is a minimum-cardinality edge geodesic transversal
set ($\mathrm{gt}_e$-set) of `SimpleGraph.cycleGraph n`. -/
theorem isEdgeGeodesicTransversalSet_cycleOddTransversalSet {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.cycleGraph n) (cycleOddTransversalSet hn) := by
  obtain ⟨m, hm⟩ := id hodd
  let x₀ : Fin n := ⟨0, by omega⟩
  let x₁ : Fin n := ⟨n / 2, by omega⟩
  let x₂ : Fin n := ⟨n - 1, by omega⟩
  have h01 : cycleEdge x₀ ≠ cycleEdge x₁ := fun h ↦ by
    have hx := cycleEdge_injective hn h; simp only [x₀, x₁, Fin.ext_iff] at hx; omega
  have h02 : cycleEdge x₀ ≠ cycleEdge x₂ := fun h ↦ by
    have hx := cycleEdge_injective hn h; simp only [x₀, x₂, Fin.ext_iff] at hx; omega
  have h12 : cycleEdge x₁ ≠ cycleEdge x₂ := fun h ↦ by
    have hx := cycleEdge_injective hn h; simp only [x₁, x₂, Fin.ext_iff] at hx; omega
  have hcard : (cycleOddTransversalSet hn).card = 3 := by
    rw [cycleOddTransversalSet_def, Finset.card_insert_of_notMem (by simp [x₀, x₁, x₂, h01, h02]),
      Finset.card_pair h12]
  rw [isEdgeGeodesicTransversalSet_iff, edgeGeodesicTransversalNum_cycleGraph_of_odd hn hodd,
    isEdgeGeodesicTransversal_cycleGraph_iff hn]
  refine ⟨⟨?_, fun a ↦ ?_⟩, hcard⟩
  · intro e he
    rw [Finset.mem_coe, mem_cycleOddTransversalSet] at he
    rw [mem_edgeSet_cycleGraph_iff hn]
    rcases he with rfl | rfl | rfl
    · exact ⟨x₀, rfl⟩
    · exact ⟨x₁, rfl⟩
    · exact ⟨x₂, rfl⟩
  · rcases eq_or_ne a.val 0 with ha0 | ha0
    · refine ⟨cycleEdge x₀, mem_cycleEdgeArc.mpr ⟨0, by omega, ?_⟩, by simp [x₀]⟩
      congr 1; ext; simp [x₀, ha0]
    · by_cases ham : a.val ≤ n / 2
      · refine ⟨cycleEdge x₁, mem_cycleEdgeArc.mpr ⟨n / 2 - a.val, by omega, ?_⟩, by simp [x₁]⟩
        congr 1; ext; simp only [x₁, cycleShift_def]
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · refine ⟨cycleEdge x₂, mem_cycleEdgeArc.mpr ⟨n - 1 - a.val, by omega, ?_⟩, by simp [x₂]⟩
        congr 1; ext; simp only [x₂, cycleShift_def]
        rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Explicit minimum $\mathrm{gt}_e$-set witness for `SimpleGraph.cycleGraph n` (`3 ≤ n`), built
from `cycleEvenTransversalSet` when `n` is even and `cycleOddTransversalSet` when `n` is odd. -/
theorem exists_isEdgeGeodesicTransversalSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset (Sym2 (Fin n)),
      IsEdgeGeodesicTransversalSet (SimpleGraph.cycleGraph n) S ∧
        S.card = if Even n then 2 else 3 := by
  by_cases heven : Even n
  · have hS := isEdgeGeodesicTransversalSet_cycleEvenTransversalSet hn heven
    exact ⟨cycleEvenTransversalSet hn, hS,
      hS.2.trans (edgeGeodesicTransversalNum_cycleGraph hn)⟩
  · have hS := isEdgeGeodesicTransversalSet_cycleOddTransversalSet hn
      (Nat.not_even_iff_odd.mp heven)
    exact ⟨cycleOddTransversalSet hn, hS,
      hS.2.trans (edgeGeodesicTransversalNum_cycleGraph hn)⟩

end CycleGraph

/-! ### 3. Complete Graphs ($K_n$, `⊤ : SimpleGraph V` and `⊤ : SimpleGraph (Fin n)`) -/

section CompleteGraph

/-- Over any nonempty vertex type `V`, a set `S : Set (Sym2 V)` is an edge geodesic transversal of
`(⊤ : SimpleGraph V)` if and only if `V` is nontrivial and `S = (⊤ : SimpleGraph V).edgeSet`. -/
theorem isEdgeGeodesicTransversal_top_iff {V : Type*} [Nonempty V] (S : Set (Sym2 V)) :
    IsEdgeGeodesicTransversal (⊤ : SimpleGraph V) S ↔
      Nontrivial V ∧ S = (⊤ : SimpleGraph V).edgeSet := by
  by_cases hnt : Nontrivial V
  · refine ⟨fun hS ↦ ⟨hnt, Set.Subset.antisymm hS.1 fun e he ↦ ?_⟩, ?_⟩
    · obtain ⟨u, v, p, hp, hpedges⟩ := exists_isMaximalGeodesic_top_edges_eq he
      obtain ⟨e', he'p, he'S⟩ := hS.2 p hp
      rw [hpedges, List.mem_singleton] at he'p
      exact he'p ▸ he'S
    · rintro ⟨-, rfl⟩
      exact isEdgeGeodesicTransversal_edgeSet SimpleGraph.connected_top
  · have _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    exact ⟨fun hS ↦ (not_isEdgeGeodesicTransversal_of_subsingleton _ S hS).elim,
      fun ⟨h, _⟩ ↦ (hnt h).elim⟩

/-- Over any vertex type `V` (including empty types), `S` is an edge geodesic transversal of
`(⊤ : SimpleGraph V)` if and only if `(IsEmpty V ∨ Nontrivial V)` and
`S = (⊤ : SimpleGraph V).edgeSet`. -/
theorem isEdgeGeodesicTransversal_top_iff_all {V : Type*} (S : Set (Sym2 V)) :
    IsEdgeGeodesicTransversal (⊤ : SimpleGraph V) S ↔
      (IsEmpty V ∨ Nontrivial V) ∧ S = (⊤ : SimpleGraph V).edgeSet := by
  by_cases hne : Nonempty V
  · have _ : Nonempty V := hne
    simp [isEdgeGeodesicTransversal_top_iff]
  · have hempty : IsEmpty V := not_nonempty_iff.mp hne
    have hS : S = ∅ := Set.eq_empty_of_forall_notMem (Sym2.ind fun a _ _ ↦ isEmptyElim a)
    have hedge : (⊤ : SimpleGraph V).edgeSet = ∅ :=
      Set.eq_empty_of_forall_notMem (Sym2.ind fun a _ _ ↦ isEmptyElim a)
    rw [hS, hedge]
    exact ⟨fun _ ↦ ⟨Or.inl hempty, rfl⟩,
      fun _ ↦ ⟨Set.empty_subset _, fun u ↦ isEmptyElim u⟩⟩

/-- For every `n : ℕ`, the edge geodesic transversal number of `(⊤ : SimpleGraph (Fin n))` equals
`n * (n - 1) / 2`. -/
theorem edgeGeodesicTransversalNum_top_fin (n : ℕ) :
    edgeGeodesicTransversalNum (⊤ : SimpleGraph (Fin n)) = n * (n - 1) / 2 := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [edgeGeodesicTransversalNum_of_subsingleton]
  · have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
    obtain ⟨S, hScard, hS⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
    have hSeq : S = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      apply Finset.coe_injective
      rw [SimpleGraph.coe_edgeFinset]
      exact ((isEdgeGeodesicTransversal_top_iff (S : Set (Sym2 (Fin n)))).mp hS).2
    rw [← hScard, hSeq, card_edgeFinset_top_fin]

/-- For `n ≥ 2`, `(⊤ : SimpleGraph (Fin n)).edgeFinset` is the unique $\mathrm{gt}_e$-set of
`(⊤ : SimpleGraph (Fin n))`. -/
theorem isEdgeGeodesicTransversalSet_top_fin_iff {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Sym2 (Fin n))) :
    IsEdgeGeodesicTransversalSet (⊤ : SimpleGraph (Fin n)) S ↔
      S = (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  rw [isEdgeGeodesicTransversalSet_iff, isEdgeGeodesicTransversal_top_iff,
    edgeGeodesicTransversalNum_top_fin]
  refine ⟨fun ⟨⟨_, hcoe⟩, _⟩ ↦
      Finset.coe_injective (hcoe.trans (SimpleGraph.coe_edgeFinset _).symm),
    ?_⟩
  rintro rfl
  exact ⟨⟨hnt, SimpleGraph.coe_edgeFinset _⟩, card_edgeFinset_top_fin n⟩

/-- For `n ≥ 2`, the edge geodesic packing number of `(⊤ : SimpleGraph (Fin n))` equals
`n * (n - 1) / 2`. -/
theorem edgeGeodesicPackingNum_top_fin {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicPackingNum (⊤ : SimpleGraph (Fin n)) = n * (n - 1) / 2 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected := SimpleGraph.connected_top
  refine le_antisymm
    ((edgeGeodesicPackingNum_le_edgeGeodesicTransversalNum hconn).trans_eq
      (edgeGeodesicTransversalNum_top_fin n)) ?_
  let pairs : Finset {ab : Fin n × Fin n // ab.1 < ab.2} := Finset.univ
  let emb : {ab : Fin n × Fin n // ab.1 < ab.2} ↪
      Σ u v : Fin n, (⊤ : SimpleGraph (Fin n)).Walk u v :=
    ⟨fun ab ↦ ⟨ab.1.1, ab.1.2,
        SimpleGraph.Walk.cons ((SimpleGraph.top_adj _ _).mpr ab.2.ne) SimpleGraph.Walk.nil⟩,
      fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg (fun x ↦ x.1) h) (congrArg (fun x ↦ x.2.1) h))⟩
  let ℱ := pairs.map emb
  have hpack : IsEdgeGeodesicPacking (⊤ : SimpleGraph (Fin n)) (ℱ : Set _) := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ hwne e he₁ he₂ ↦ ?_⟩
    · obtain ⟨ab, -, rfl⟩ := Finset.mem_map.mp hw
      exact (isMaximalGeodesic_top_iff _).mpr ⟨ab.2.ne, rfl⟩
    · obtain ⟨⟨⟨a₁, b₁⟩, hlt₁⟩, -, rfl⟩ := Finset.mem_map.mp hw₁
      obtain ⟨⟨⟨a₂, b₂⟩, hlt₂⟩, -, rfl⟩ := Finset.mem_map.mp hw₂
      change e ∈ [s(a₁, b₁)] at he₁
      change e ∈ [s(a₂, b₂)] at he₂
      rw [List.mem_singleton] at he₁ he₂
      rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwne rfl
      · exact (lt_asymm hlt₁ hlt₂).elim
  have hbij : ℱ.card = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    have hedge : (Finset.univ : Finset {ab : Fin n × Fin n // ab.1 < ab.2}).map
        ⟨fun ab ↦ s(ab.1.1, ab.1.2), fun ab₁ ab₂ h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Subtype.ext (Prod.ext h1 h2)
          · exact (lt_asymm ab₁.2 (h1 ▸ h2 ▸ ab₂.2)).elim⟩ =
        (⊤ : SimpleGraph (Fin n)).edgeFinset := by
      ext e
      simp only [Finset.mem_map, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
      refine Sym2.ind (fun u v ↦ ?_) e
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      refine ⟨fun ⟨ab, heq⟩ ↦ ?_, fun huv ↦ ?_⟩
      · change s(ab.1.1, ab.1.2) = s(u, v) at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ab.2.ne
        · exact ab.2.ne.symm
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · exact ⟨⟨(u, v), hlt⟩, rfl⟩
        · exact ⟨⟨(v, u), hgt⟩, Sym2.eq_swap⟩
    rw [← hedge, Finset.card_map, Finset.card_map]
  rw [← card_edgeFinset_top_fin n, ← hbij]
  exact card_le_edgeGeodesicPackingNum hconn hpack

end CompleteGraph

/-! ### 4. Star Graphs ($K_{1,n}$, `SimpleGraph.starGraph` and `completeBipartiteGraph`) -/

section StarGraph

private lemma connected_starGraph_fin (n : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).Connected := by
  have _ : Nonempty (Fin (n + 1)) := ⟨0⟩
  have hreach0 : ∀ u : Fin (n + 1), (SimpleGraph.starGraph (0 : Fin (n + 1))).Reachable 0 u :=
    fun u ↦ by
      by_cases hu : u = 0
      · subst hu; exact SimpleGraph.Reachable.rfl
      · exact (SimpleGraph.starGraph_center_adj (Ne.symm hu)).reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private lemma exists_leaf_of_mem_edgeSet_starGraph_fin {n : ℕ} {e : Sym2 (Fin (n + 1))}
    (he : e ∈ (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeSet) :
    ∃ u : Fin (n + 1), u ≠ 0 ∧ e = s(0, u) := by
  refine Sym2.ind (fun a b hab ↦ ?_) e he
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj] at hab
  rcases hab with ⟨hab_ne, rfl | rfl⟩
  · exact ⟨b, hab_ne.symm, rfl⟩
  · exact ⟨a, hab_ne, Sym2.eq_swap⟩

private lemma leaf_eq_of_star_edge_eq {n : ℕ} {u v : Fin (n + 1)} (hu : u ≠ 0)
    (heq : (s((0 : Fin (n + 1)), u) : Sym2 (Fin (n + 1))) = s(0, v)) : u = v := by
  rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨-, hu0⟩
  · exact h
  · exact (hu hu0).elim

/-- For `n ≥ 2`, a set `S` hits all maximal geodesics of
`SimpleGraph.starGraph (0 : Fin (n + 1))` if and only if for every pair of distinct nonzero leaves
`u ≠ v`, either `s(0, u) ∈ S` or `s(0, v) ∈ S`. -/
theorem isEdgeGeodesicHitting_starGraph_fin_iff {n : ℕ} (hn : 2 ≤ n)
    (S : Set (Sym2 (Fin (n + 1)))) :
    IsEdgeGeodesicHitting (SimpleGraph.starGraph (0 : Fin (n + 1))) S ↔
      ∀ u v : Fin (n + 1), u ≠ 0 → v ≠ 0 → u ≠ v → s(0, u) ∈ S ∨ s(0, v) ∈ S := by
  refine ⟨fun hS u v hu hv huv ↦ ?_, fun hall u v p hp ↦ ?_⟩
  · obtain ⟨e, hep, heS⟩ := hS (starLeafWalk hu hv) (isMaximalGeodesic_starLeafWalk hu hv huv)
    rw [edges_starLeafWalk, List.mem_cons, List.mem_singleton] at hep
    rcases hep with rfl | rfl
    · exact Or.inl (Sym2.eq_swap ▸ heS)
    · exact Or.inr heS
  · obtain ⟨hu, hv, huv, rfl⟩ := (isMaximalGeodesic_starGraph_fin_iff hn p).mp hp
    rcases hall u v hu hv huv with huS | hvS
    · exact ⟨s(u, 0), by simp, Sym2.eq_swap ▸ huS⟩
    · exact ⟨s(0, v), by simp, hvS⟩

/-- For `n ≥ 2`, `S` is an edge geodesic transversal of
`SimpleGraph.starGraph (0 : Fin (n + 1))` if and only if `S` is a subset of the star edge set that
omits at most one leaf edge. -/
theorem isEdgeGeodesicTransversal_starGraph_fin_iff {n : ℕ} (hn : 2 ≤ n)
    (S : Set (Sym2 (Fin (n + 1)))) :
    IsEdgeGeodesicTransversal (SimpleGraph.starGraph (0 : Fin (n + 1))) S ↔
      S ⊆ (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeSet ∧
        ∀ u v : Fin (n + 1), u ≠ 0 → v ≠ 0 → u ≠ v → s(0, u) ∈ S ∨ s(0, v) ∈ S :=
  and_congr_right fun _ ↦ isEdgeGeodesicHitting_starGraph_fin_iff hn S

/-- For `n ≥ 2`, deleting any single edge `e` from
`(SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset` yields an edge geodesic transversal. -/
theorem isEdgeGeodesicTransversal_starGraph_fin_erase {n : ℕ} (hn : 2 ≤ n)
    {e : Sym2 (Fin (n + 1))}
    (he : e ∈ (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset) :
    IsEdgeGeodesicTransversal (SimpleGraph.starGraph (0 : Fin (n + 1)))
      (((SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset.erase e :
        Finset (Sym2 (Fin (n + 1)))) : Set (Sym2 (Fin (n + 1)))) := by
  obtain ⟨w, hw0, rfl⟩ :=
    exists_leaf_of_mem_edgeSet_starGraph_fin (SimpleGraph.mem_edgeFinset.mp he)
  rw [isEdgeGeodesicTransversal_starGraph_fin_iff hn]
  refine ⟨fun d hd ↦ SimpleGraph.mem_edgeFinset.mp (Finset.erase_subset _ _ hd),
    fun u v hu hv huv ↦ ?_⟩
  by_cases huw : u = w
  · subst huw
    refine Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hv_eq ↦ huv ?_,
      SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.starGraph_center_adj hv.symm)⟩))
    exact (leaf_eq_of_star_edge_eq hv hv_eq).symm
  · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hu_eq ↦ huw ?_,
      SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.starGraph_center_adj hu.symm)⟩))
    exact leaf_eq_of_star_edge_eq hu hu_eq

/-- For every `n ≥ 2`, the edge geodesic transversal number of
`SimpleGraph.starGraph (0 : Fin (n + 1))` equals `n - 1`. -/
theorem edgeGeodesicTransversalNum_starGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin (n + 1))) = n - 1 := by
  let G := SimpleGraph.starGraph (0 : Fin (n + 1))
  have _ : Nontrivial (Fin (n + 1)) := ⟨⟨0, Fin.last n, by simp [Fin.ext_iff]; omega⟩⟩
  have hconn : G.Connected := connected_starGraph_fin n
  refine le_antisymm ?_ ?_
  · have hlast : s((0 : Fin (n + 1)), Fin.last n) ∈ G.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.starGraph_center_adj (by simp [Fin.ext_iff]; omega))
    have htrans := isEdgeGeodesicTransversal_starGraph_fin_erase hn hlast
    have hcard : (G.edgeFinset.erase s(0, Fin.last n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem hlast, card_edgeFinset_starGraph_fin]
    exact (edgeGeodesicTransversalNum_le_of_isEdgeGeodesicTransversal htrans).trans_eq hcard
  · obtain ⟨T, hTcard, hT⟩ := exists_finset_card_eq_edgeGeodesicTransversalNum hconn
    rw [← hTcard]
    by_contra hlt
    have hTsub : T ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hT.1 he)
    have hsdiff : 1 < (G.edgeFinset \ T).card := by
      rw [Finset.card_sdiff_of_subset hTsub, card_edgeFinset_starGraph_fin]; omega
    obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ := Finset.one_lt_card.mp hsdiff
    rw [Finset.mem_sdiff] at he₁ he₂
    obtain ⟨u, hu0, rfl⟩ :=
      exists_leaf_of_mem_edgeSet_starGraph_fin (SimpleGraph.mem_edgeFinset.mp he₁.1)
    obtain ⟨v, hv0, rfl⟩ :=
      exists_leaf_of_mem_edgeSet_starGraph_fin (SimpleGraph.mem_edgeFinset.mp he₂.1)
    have huv : u ≠ v := fun h ↦ he₁₂ (congrArg (fun z ↦ s(0, z)) h)
    rcases ((isEdgeGeodesicTransversal_starGraph_fin_iff hn _).mp hT).2 u v hu0 hv0 huv with
      huT | hvT
    · exact he₁.2 huT
    · exact he₂.2 hvT

/-- For every `n ≥ 2`, the edge geodesic transversal number of
`completeBipartiteGraph (Fin 1) (Fin n)` equals `n - 1`. -/
theorem edgeGeodesicTransversalNum_completeBipartiteGraph_one {n : ℕ} (hn : 2 ≤ n) :
    edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin n)) = n - 1 :=
  (Iso.edgeGeodesicTransversalNum_eq (completeBipartiteStarIso n)).trans
    (edgeGeodesicTransversalNum_starGraph_fin hn)

/-- For `n ≥ 2`, a finite edge subset `S` is a $\mathrm{gt}_e$-set of
`SimpleGraph.starGraph (0 : Fin (n + 1))` if and only if `S` is obtained by deleting a single edge
from `(SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset`. -/
theorem isEdgeGeodesicTransversalSet_starGraph_fin_iff {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Sym2 (Fin (n + 1)))) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.starGraph (0 : Fin (n + 1))) S ↔
      ∃ e ∈ (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset,
        S = (SimpleGraph.starGraph (0 : Fin (n + 1))).edgeFinset.erase e := by
  let G := SimpleGraph.starGraph (0 : Fin (n + 1))
  rw [isEdgeGeodesicTransversalSet_iff, edgeGeodesicTransversalNum_starGraph_fin hn]
  refine ⟨fun ⟨hS, hScard⟩ ↦ ?_, ?_⟩
  · have hsub : S ⊆ G.edgeFinset := fun d hd ↦ SimpleGraph.mem_edgeFinset.mpr (hS.1 hd)
    have hdiff : (G.edgeFinset \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_edgeFinset_starGraph_fin, hScard]; omega
    obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hdiff
    have he : e ∈ G.edgeFinset :=
      (Finset.mem_sdiff.mp (heq ▸ Finset.mem_singleton_self e)).1
    refine ⟨e, he, Finset.ext fun d ↦ ?_⟩
    rw [Finset.mem_erase]
    refine ⟨fun hdS ↦ ⟨fun hde ↦ ?_, hsub hdS⟩, fun ⟨hde, hdG⟩ ↦ ?_⟩
    · have : e ∈ G.edgeFinset \ S := heq ▸ Finset.mem_singleton_self e
      exact (Finset.mem_sdiff.mp this).2 (hde ▸ hdS)
    · by_contra hdnot
      have hd_diff : d ∈ G.edgeFinset \ S := Finset.mem_sdiff.mpr ⟨hdG, hdnot⟩
      exact hde (Finset.mem_singleton.mp (heq ▸ hd_diff))
  · rintro ⟨e, he, rfl⟩
    refine ⟨isEdgeGeodesicTransversal_starGraph_fin_erase hn he, ?_⟩
    rw [Finset.card_erase_of_mem he, card_edgeFinset_starGraph_fin]

/-- On $K_{1,0} \cong K_1$ (`SimpleGraph.starGraph (0 : Fin 1)`), the edge geodesic transversal
number is `0`. -/
theorem edgeGeodesicTransversalNum_starGraph_fin_zero :
    edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin 1)) = 0 :=
  edgeGeodesicTransversalNum_of_subsingleton _

/-- On `completeBipartiteGraph (Fin 1) (Fin 0)`, the edge geodesic transversal number is `0`. -/
theorem edgeGeodesicTransversalNum_completeBipartiteGraph_one_zero :
    edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin 0)) = 0 :=
  (Iso.edgeGeodesicTransversalNum_eq (completeBipartiteStarIso 0)).trans
    edgeGeodesicTransversalNum_starGraph_fin_zero

/-- Boundary case `n = 1` ($K_{1,1} \cong K_2$):
`edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin 2)) = 1`. -/
theorem edgeGeodesicTransversalNum_starGraph_fin_one :
    edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin 2)) = 1 := by
  rw [starGraph_fin_two_eq_top, edgeGeodesicTransversalNum_top_fin]

/-- Boundary case `n = 1` ($K_{1,1} \cong K_2$):
`edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin 1)) = 1`. -/
theorem edgeGeodesicTransversalNum_completeBipartiteGraph_one_one :
    edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin 1)) = 1 :=
  (Iso.edgeGeodesicTransversalNum_eq (completeBipartiteStarIso 1)).trans
    edgeGeodesicTransversalNum_starGraph_fin_one

/-- Sharpness of `2 ≤ n` in `edgeGeodesicTransversalNum_starGraph_fin`: at `n = 1`,
`edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin 2)) ≠ 1 - 1`. -/
theorem edgeGeodesicTransversalNum_starGraph_fin_one_ne_zero :
    edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin 2)) ≠ 1 - 1 := by
  rw [edgeGeodesicTransversalNum_starGraph_fin_one]; decide

/-- Sharpness of `2 ≤ n` in `edgeGeodesicTransversalNum_completeBipartiteGraph_one`: at `n = 1`,
`edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin 1)) ≠ 1 - 1`. -/
theorem edgeGeodesicTransversalNum_completeBipartiteGraph_one_one_ne_zero :
    edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin 1)) ≠ 1 - 1 := by
  rw [edgeGeodesicTransversalNum_completeBipartiteGraph_one_one]; decide

/-- Side-by-side comparison of vertex and edge geodesic transversal numbers on
`SimpleGraph.starGraph (0 : Fin (n + 1))` for `n ≥ 2`: $\mathrm{gt}(K_{1,n}) = 1$ whereas
$\mathrm{gt}_e(K_{1,n}) = n - 1$. -/
theorem starGraph_geodesicTransversalNum_vs_edgeGeodesicTransversalNum {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).geodesicTransversalNum = 1 ∧
      edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin (n + 1))) = n - 1 :=
  ⟨geodesicTransversalNum_starGraph_fin n, edgeGeodesicTransversalNum_starGraph_fin hn⟩

/-- Side-by-side comparison of vertex and edge geodesic transversal numbers on
`completeBipartiteGraph (Fin 1) (Fin n)` for `n ≥ 2`: $\mathrm{gt}(K_{1,n}) = 1$ whereas
$\mathrm{gt}_e(K_{1,n}) = n - 1$. -/
theorem completeBipartiteGraph_one_geodesicTransversalNum_vs_edgeGeodesicTransversalNum
    {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin n)).geodesicTransversalNum = 1 ∧
      edgeGeodesicTransversalNum (completeBipartiteGraph (Fin 1) (Fin n)) = n - 1 :=
  ⟨geodesicTransversalNum_completeBipartiteGraph_one n,
    edgeGeodesicTransversalNum_completeBipartiteGraph_one hn⟩

/-- For every `n ≥ 3`, the vertex geodesic transversal number of $K_{1,n}$ is strictly smaller than
its edge geodesic transversal number. -/
theorem geodesicTransversalNum_lt_edgeGeodesicTransversalNum_starGraph_fin {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin (n + 1))).geodesicTransversalNum <
      edgeGeodesicTransversalNum (SimpleGraph.starGraph (0 : Fin (n + 1))) := by
  rw [geodesicTransversalNum_starGraph_fin,
    edgeGeodesicTransversalNum_starGraph_fin (by omega : 2 ≤ n)]
  omega

end StarGraph

/-! ### 5. Hypercube Graphs ($Q_r$, `SimpleGraph.hypercubeGraph r`) -/

section Hypercube

/-- As a set of edges, `hypercubeCoordZeroCut r` coincides with the coordinate-zero edge cut
`edgeCut (SimpleGraph.hypercubeGraph (r + 1)) {v | v 0 = false}`. -/
theorem coe_hypercubeCoordZeroCut_eq_edgeCut (r : ℕ) :
    (hypercubeCoordZeroCut r : Set (Sym2 (Fin (r + 1) → Bool))) =
      edgeCut (SimpleGraph.hypercubeGraph (r + 1))
        {v : Fin (r + 1) → Bool | v 0 = false} :=
  coe_hypercubeCoordZeroCut_eq_cutSet r

/-- As a finite edge set, `hypercubeCoordZeroCut r` agrees with
`edgeCutFinset (SimpleGraph.hypercubeGraph (r + 1))` for `{v | v 0 = false}`. -/
theorem hypercubeCoordZeroCut_eq_edgeCutFinset (r : ℕ) :
    hypercubeCoordZeroCut r =
      edgeCutFinset (SimpleGraph.hypercubeGraph (r + 1))
        (Finset.univ.filter fun v : Fin (r + 1) → Bool ↦ v 0 = false) := by
  apply Finset.coe_injective
  rw [coe_hypercubeCoordZeroCut_eq_edgeCut, coe_edgeCutFinset]
  congr 1
  ext v
  simp

/-- `hypercubeCoordZeroCut r` is an edge cut of `SimpleGraph.hypercubeGraph (r + 1)`. -/
theorem isEdgeCut_hypercubeCoordZeroCut (r : ℕ) :
    IsEdgeCut (SimpleGraph.hypercubeGraph (r + 1))
      (hypercubeCoordZeroCut r : Set (Sym2 (Fin (r + 1) → Bool))) := by
  rw [coe_hypercubeCoordZeroCut_eq_edgeCut]
  exact isEdgeCut_edgeCut_of_induce_connected
    (connected_induce_coordZero_false r) (connected_induce_compl_coordZero_false r)

/-- Removing `hypercubeCoordZeroCut r` disconnects `SimpleGraph.hypercubeGraph (r + 1)` into
exactly two connected components ($Q_r^0$ and $Q_r^1$). -/
theorem hasTwoConnectedComponents_deleteEdges_hypercubeCoordZeroCut (r : ℕ) :
    HasTwoConnectedComponents
      ((SimpleGraph.hypercubeGraph (r + 1)).deleteEdges
        (hypercubeCoordZeroCut r : Set (Sym2 (Fin (r + 1) → Bool)))) := by
  rw [coe_hypercubeCoordZeroCut_eq_edgeCut]
  exact hasTwoConnectedComponents_deleteEdges_edgeCut
    (connected_induce_coordZero_false r) (connected_induce_compl_coordZero_false r)

/-- Every maximal geodesic `p` in `SimpleGraph.hypercubeGraph (r + 1)` intersects
`hypercubeCoordZeroCut r` in a set of cardinality `1`. -/
theorem ncard_edgeSet_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic {r : ℕ}
    {u v : Fin (r + 1) → Bool} {p : (SimpleGraph.hypercubeGraph (r + 1)).Walk u v}
    (hp : p.IsMaximalGeodesic) :
    (p.edgeSet ∩ (hypercubeCoordZeroCut r : Set (Sym2 (Fin (r + 1) → Bool)))).ncard = 1 :=
  (ncard_edgeSet_inter_eq_one_iff_existsUnique p _).mpr
    (existsUnique_mem_hypercubeCoordZeroCut_of_isMaximalGeodesic hp)

/-- For every `r : ℕ`, `evenParityHypercubePacking r` is an edge geodesic packing in
`SimpleGraph.hypercubeGraph r`. -/
theorem isEdgeGeodesicPacking_evenParityHypercubePacking (r : ℕ) :
    IsEdgeGeodesicPacking (SimpleGraph.hypercubeGraph r)
      (evenParityHypercubePacking r :
        Set (Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v)) :=
  ⟨fun _ hp ↦ isMaximalGeodesic_of_mem_evenParityHypercubePacking hp,
    fun p hp q hq hpq ↦ pairwise_edges_disjoint_evenParityHypercubePacking r p hp q hq hpq⟩

/-- The four antipodal walks in `fig2Q3Packing` form an edge geodesic packing in
`SimpleGraph.hypercubeGraph 3`. -/
theorem isEdgeGeodesicPacking_fig2Q3Packing :
    IsEdgeGeodesicPacking (SimpleGraph.hypercubeGraph 3)
      (fig2Q3Packing : Set (Σ u v : Fin 3 → Bool, (SimpleGraph.hypercubeGraph 3).Walk u v)) :=
  ⟨fun _ hp ↦ isMaximalGeodesic_of_mem_fig2Q3Packing hp,
    fun p hp q hq hpq ↦ pairwise_edges_disjoint_fig2Q3Packing p hp q hq hpq⟩

/-- Inductive doubling via `doubleHypercubePacking` preserves `IsEdgeGeodesicPacking` whenever
`1 ≤ k` and the walks in `ℱ` have pairwise distinct endpoints. -/
theorem isEdgeGeodesicPacking_doubleHypercubePacking {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Σ u v : Fin k → Bool, (SimpleGraph.hypercubeGraph k).Walk u v)}
    (hpack : IsEdgeGeodesicPacking (SimpleGraph.hypercubeGraph k) (ℱ : Set _))
    (hend : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2.1) :
    IsEdgeGeodesicPacking (SimpleGraph.hypercubeGraph (k + 1))
      (doubleHypercubePacking ℱ : Set _) :=
  ⟨fun _ hw ↦ isMaximalGeodesic_of_mem_doubleHypercubePacking hpack.1 hw,
    fun w₁ hw₁ w₂ hw₂ hwne ↦ pairwise_edges_disjoint_doubleHypercubePacking hk hpack.1
      (fun _ hp _ hq hpq ↦ hpack.2 hp hq hpq) hend w₁ hw₁ w₂ hw₂ hwne⟩

/-- Every finite edge geodesic packing in `SimpleGraph.hypercubeGraph r` (`1 ≤ r`) has cardinality
at most `2 ^ (r - 1)`, since each maximal geodesic uses `r` edges out of `r * 2 ^ (r - 1)`. -/
theorem card_le_pow_of_isEdgeGeodesicPacking_hypercubeGraph {r : ℕ} (hr : 1 ≤ r)
    {ℱ : Finset (Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v)}
    (hℱ : IsEdgeGeodesicPacking (SimpleGraph.hypercubeGraph r) (ℱ : Set _)) :
    ℱ.card ≤ 2 ^ (r - 1) := by
  have hsub : ℱ.biUnion (fun p ↦ p.2.2.edges.toFinset) ⊆
      (SimpleGraph.hypercubeGraph r).edgeFinset := by
    intro e he
    obtain ⟨p, -, hep⟩ := Finset.mem_biUnion.mp he
    exact SimpleGraph.mem_edgeFinset.mpr (p.2.2.edges_subset_edgeSet (List.mem_toFinset.mp hep))
  have hdisj : (ℱ : Set _).PairwiseDisjoint
      (fun p : Σ u v : Fin r → Bool, (SimpleGraph.hypercubeGraph r).Walk u v ↦
        p.2.2.edges.toFinset) :=
    fun p hp q hq hpq ↦ Finset.disjoint_left.mpr fun e hep heq ↦
      hℱ.2 hp hq hpq e (List.mem_toFinset.mp hep) (List.mem_toFinset.mp heq)
  have hcard_each : ∀ p ∈ ℱ, p.2.2.edges.toFinset.card = r := fun p hp ↦ by
    have hmax := hℱ.1 p hp
    rw [List.toFinset_card_of_nodup hmax.isPath.edges_nodup, SimpleGraph.Walk.length_edges,
      SimpleGraph.length_eq_of_isMaximalGeodesic_hypercubeGraph hmax]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul,
    SimpleGraph.card_edgeFinset_hypercubeGraph, mul_comm ℱ.card r] at hle
  exact Nat.le_of_mul_le_mul_left hle hr

/-- For every `r ≥ 1`, the edge geodesic packing number of `SimpleGraph.hypercubeGraph r` equals
`2 ^ (r - 1)`. -/
theorem edgeGeodesicPackingNum_hypercubeGraph {r : ℕ} (hr : 1 ≤ r) :
    edgeGeodesicPackingNum (SimpleGraph.hypercubeGraph r) = 2 ^ (r - 1) := by
  have _ : Nontrivial (Fin r → Bool) :=
    ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h ⟨0, hr⟩)⟩⟩
  have hconn := SimpleGraph.connected_hypercubeGraph r
  obtain ⟨ℱ, hℱcard, hℱ⟩ := exists_finset_card_eq_edgeGeodesicPackingNum hconn
  refine le_antisymm (hℱcard ▸ card_le_pow_of_isEdgeGeodesicPacking_hypercubeGraph hr hℱ) ?_
  rw [← card_evenParityHypercubePacking hr]
  exact card_le_edgeGeodesicPackingNum hconn (isEdgeGeodesicPacking_evenParityHypercubePacking r)

/-- The coordinate-zero cut `hypercubeCoordZeroCut r` is a minimum-cardinality edge geodesic
transversal set ($\mathrm{gt}_e$-set) of `SimpleGraph.hypercubeGraph (r + 1)`. -/
theorem isEdgeGeodesicTransversalSet_hypercubeCoordZeroCut (r : ℕ) :
    IsEdgeGeodesicTransversalSet (SimpleGraph.hypercubeGraph (r + 1))
      (hypercubeCoordZeroCut r) :=
  isEdgeGeodesicTransversalSet_of_isEdgeCut (isEdgeCut_hypercubeCoordZeroCut r)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic hp)
    ⟨evenParityHypercubePacking (r + 1),
      by rw [card_hypercubeCoordZeroCut, card_evenParityHypercubePacking (Nat.succ_pos r)]; rfl,
      isEdgeGeodesicPacking_evenParityHypercubePacking (r + 1)⟩

/-- For every `r : ℕ`, `edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph (r + 1)) = 2 ^ r`,
established via the edge-cut transversal theorem applied to `hypercubeCoordZeroCut r` and
`evenParityHypercubePacking (r + 1)`. -/
theorem edgeGeodesicTransversalNum_hypercubeGraph_succ (r : ℕ) :
    edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph (r + 1)) = 2 ^ r := by
  rw [← card_hypercubeCoordZeroCut r]
  exact edgeGeodesicTransversalNum_eq_card_of_isEdgeCut (isEdgeCut_hypercubeCoordZeroCut r)
    (fun _ _ _ hp ↦ ncard_edgeSet_inter_hypercubeCoordZeroCut_of_isMaximalGeodesic hp)
    ⟨evenParityHypercubePacking (r + 1),
      by rw [card_hypercubeCoordZeroCut, card_evenParityHypercubePacking (Nat.succ_pos r)]; rfl,
      isEdgeGeodesicPacking_evenParityHypercubePacking (r + 1)⟩

/-- **Edge geodesic transversal number of the $r$-dimensional hypercube**: for every `r ≥ 1`,
`edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph r) = 2 ^ (r - 1)`. -/
theorem edgeGeodesicTransversalNum_hypercubeGraph {r : ℕ} (hr : 1 ≤ r) :
    edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph r) = 2 ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  exact edgeGeodesicTransversalNum_hypercubeGraph_succ k

/-- On the 0-dimensional hypercube $Q_0$ (one vertex, zero edges), the edge geodesic transversal
number is `0`. -/
theorem edgeGeodesicTransversalNum_hypercubeGraph_zero :
    edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph 0) = 0 :=
  edgeGeodesicTransversalNum_of_subsingleton _

/-- Sharpness of `1 ≤ r` in `edgeGeodesicTransversalNum_hypercubeGraph`: on $Q_0$,
`edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph 0) ≠ 1`. -/
theorem edgeGeodesicTransversalNum_hypercubeGraph_zero_ne_one :
    edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph 0) ≠ 1 := by
  rw [edgeGeodesicTransversalNum_hypercubeGraph_zero]; decide

/-- On the three-dimensional hypercube $Q_3$, the edge geodesic transversal number equals `4`. -/
theorem edgeGeodesicTransversalNum_hypercubeGraph_three :
    edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph 3) = 4 :=
  edgeGeodesicTransversalNum_hypercubeGraph_succ 2

/-- On $Q_3$, the vertex geodesic transversal number (`3`) is strictly smaller than the edge
geodesic transversal number (`4 = 2 ^ (3 - 1)`). -/
theorem geodesicTransversalNum_lt_edgeGeodesicTransversalNum_hypercubeGraph_three :
    (SimpleGraph.hypercubeGraph 3).geodesicTransversalNum <
      edgeGeodesicTransversalNum (SimpleGraph.hypercubeGraph 3) := by
  rw [geodesicTransversalNum_hypercubeGraph_three_eq_three,
    edgeGeodesicTransversalNum_hypercubeGraph_three]
  decide

end Hypercube

end Papers.arxiv_2610_36821
