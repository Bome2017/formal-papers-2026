module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunal Garg and Xi Yu, "Hybrid topology control: a dynamic leader-based distributed edge-addition
and deletion mechanism", arXiv:2603.13529v1 (submitted 2026-03-13, updated 2026-03-17),
https://arxiv.org/abs/2603.13529. Original paper copyright (c) 2026 Kunal Garg and Xi Yu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.BrandesBetweenness
public import Papers.arxiv_2603_13529.Preliminaries

/-!
# Confirmation Delay, Brandes Dynamic Shortest-Path Updates, and Central Node Re-Election

This module formalizes Sections 4.5 ("Decision implementation") and 4.6 ("New central node
selection") of Kunal Garg and Xi Yu, *"Hybrid topology control: a dynamic leader-based distributed
edge-addition and deletion mechanism"* (`IROS_main.tex`, lines
682–699), directly on `Mathlib` `SimpleGraph`,
`PaperLib.Combinatorics.SimpleGraph.BrandesBetweenness`, and
`Papers.arxiv_2603_13529.Preliminaries`:

1. **Confirmation round-trip communication delay bound (Section 4.5, lines 684–686)**:
   - Proves `Papers.arxiv_2603_13529.dist_le_radius_toNat_of_mem_center` and
     `Papers.arxiv_2603_13529.confirmationDelayBound`, showing that for any central node
     `v_c ∈ G.center` and any pair of vertices `u, w : V` in a finite connected graph with per-hop
     delay `δT ≥ 0`, `(G.dist v_c u + G.dist v_c w : ℝ) * δT ≤ 2 * (G.radius.toNat : ℝ) * δT` and
     `≤ 2 * (G.diam : ℝ) * δT`.
2. **Dynamic shortest-path stability & Brandes edge-dependency test (Section 4.6, lines 693–697)**:
   - Connects directly to `BrandesBetweenness`: proves
     `Papers.arxiv_2603_13529.dist_le_dist_deleteEdges` (edge deletion cannot shorten finite
     distances on pairs remaining reachable),
     `Papers.arxiv_2603_13529.dist_deleteEdges_eq_of_exists_walk_disjoint` and
     `Papers.arxiv_2603_13529.dist_deleteEdges_singleton_eq_of_exists_walk_avoiding` (shortest
     walks avoiding deleted edges preserve `edist` and `dist`), and
     `Papers.arxiv_2603_13529.brandes_all_shortest_paths_traverse_edge_iff` (plus
     `Papers.arxiv_2603_13529.brandes_edist_lt_deleteEdges_singleton_iff` and
     `Papers.arxiv_2603_13529.brandes_dist_traverse_edge_iff_of_connected`) characterizing when
     every shortest `u`--`v` walk traverses `s(a, b)` via the piecewise Brandes count formula.
3. **Repaired eccentricity stability criterion and line 697 counterexample**:
   - Formalizes `Papers.arxiv_2603_13529.eccent_deleteEdges_singleton_eq_of_forall_affected_le`
     (whose converse also holds via `SimpleGraph.eccent_deleteEdges_singleton_eq_iff`) and its
     zero-affected specialization
     `Papers.arxiv_2603_13529.eccent_deleteEdges_singleton_eq_of_forall_lt`.
   - Exhibits `Papers.arxiv_2603_13529.erratum_farthest_unaffected_eccent_counterexample` on
     `cycleGraph 4` (`u = 0`, `e = s(0, 3)`): all pre-deletion farthest vertices from `0` (uniquely
     `v = 2`) keep unchanged distance `2`, yet `(cycleGraph 4).deleteEdges {s(0, 3)}` remains
     connected and increases `eccent 0` from `2` to `3` because the non-farthest vertex `v = 3` is
     affected.
4. **Post-reconfiguration central node re-election and `cycleGraph 4` shift witness**:
   - Proves `Papers.arxiv_2603_13529.exists_reconfig_centralNode` for any connected
     post-reconfiguration graph `G'` on `[Finite V]`, and certifies
     `Papers.arxiv_2603_13529.cycleGraph_four_deleteEdges_centralNode_shift` (plus
     `Papers.arxiv_2603_13529.confirmationDelayBound_reconfig_witness`) showing that deleting
     `s(0, 3)` from `cycleGraph 4` yields `pathGraph 4` whose center shifts from `Set.univ`
     (containing `0`) to `{1, 2}`.

## Main declarations

- `Papers.arxiv_2603_13529.dist_le_radius_toNat_of_mem_center`
- `Papers.arxiv_2603_13529.confirmationDelayBound`
- `Papers.arxiv_2603_13529.dist_le_dist_deleteEdges`
- `Papers.arxiv_2603_13529.dist_deleteEdges_eq_of_exists_walk_disjoint`
- `Papers.arxiv_2603_13529.dist_deleteEdges_singleton_eq_of_exists_walk_avoiding`
- `Papers.arxiv_2603_13529.brandes_all_shortest_paths_traverse_edge_iff`
- `Papers.arxiv_2603_13529.brandes_edist_lt_deleteEdges_singleton_iff`
- `Papers.arxiv_2603_13529.brandes_dist_traverse_edge_iff_of_connected`
- `Papers.arxiv_2603_13529.eccent_deleteEdges_singleton_eq_of_forall_affected_le`
- `Papers.arxiv_2603_13529.eccent_deleteEdges_singleton_eq_of_forall_lt`
- `Papers.arxiv_2603_13529.erratum_farthest_unaffected_eccent_counterexample`
- `Papers.arxiv_2603_13529.erratum_cycleGraph_four_affected_nonfarthest`
- `Papers.arxiv_2603_13529.exists_reconfig_centralNode`
- `Papers.arxiv_2603_13529.cycleGraph_four_deleteEdges_centralNode_shift`
- `Papers.arxiv_2603_13529.confirmationDelayBound_reconfig_witness`

## Source correspondence

Corresponds to `IROS_main.tex`, Section 4.5 ("Decision
implementation", lines 682–692) and Section 4.6 ("New central node selection", lines 693–699):
- Lines 684–686 (confirmation round-trip communication delay bounded by $2\,\mathrm{rad}(G)$ hops):
  `dist_le_radius_toNat_of_mem_center`, `confirmationDelayBound`,
  `confirmationDelayBound_reconfig_witness`.
- Lines 694–696 (edge deletion can only increase distances, only when every shortest path uses a
  deleted edge; paths avoiding `E_d` preserve distances): `dist_le_dist_deleteEdges`,
  `dist_deleteEdges_eq_of_exists_walk_disjoint`,
  `dist_deleteEdges_singleton_eq_of_exists_walk_avoiding`.
- Lines 696–697 (Brandes shortest-path count test for edge traversal by all shortest paths):
  `brandes_all_shortest_paths_traverse_edge_iff`,
  `brandes_edist_lt_deleteEdges_singleton_iff`,
  `brandes_dist_traverse_edge_iff_of_connected`.
- Lines 697–698 (eccentricity stability under single-edge deletion, repaired sufficient/necessary
  criterion, and counterexample to farthest-only recomputation):
  `eccent_deleteEdges_singleton_eq_of_forall_affected_le`,
  `eccent_deleteEdges_singleton_eq_of_forall_lt`,
  `erratum_farthest_unaffected_eccent_counterexample`,
  `erratum_cycleGraph_four_affected_nonfarthest`.
- Lines 693–695, 697–698 (re-election of central node `v' ∈ argmin_{v ∈ V} e_{G'}(v)`):
  `exists_reconfig_centralNode`, `cycleGraph_four_deleteEdges_centralNode_shift`.

## Formalization notes

See `Papers/arxiv_2603_13529/README.md` (`## Formalization Notes`) for details on the Section 4.6
eccentricity-update counterexample (`cycleGraph 4`, `u = 0`, `e = s(0, 3)`) and the repaired
criterion `eccent_deleteEdges_singleton_eq_of_forall_affected_le`. Routine hypotheses made explicit
in signatures: `[Finite V]` and `G.Connected` prevent Mathlib's `ENat.toNat ⊤ = 0` truncation on
`radius`, `ediam`, and `eccent`, and `(G.deleteEdges E_d).Reachable u v` in
`dist_le_dist_deleteEdges` guards against the `dist = 0` default on disconnected pairs.
-/

public section

namespace Papers.arxiv_2603_13529

open SimpleGraph

/-! ### 1. Confirmation Round-Trip Communication Delay Bound (Section 4.5) -/

section ConfirmationDelay

/-- In a finite connected graph `G`, every vertex `u` lies at finite shortest-path distance at most
`G.radius.toNat` from any central node `v_c ∈ G.center`. -/
theorem dist_le_radius_toNat_of_mem_center {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {v_c : V} (hv_c : v_c ∈ G.center) (u : V) :
    G.dist v_c u ≤ G.radius.toNat := by
  have : Nonempty V := hG.nonempty
  have hrad_ne : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr hG
  have hed_le : G.edist v_c u ≤ G.radius := by
    calc G.edist v_c u ≤ G.eccent v_c := G.edist_le_eccent
      _ = G.radius := (G.mem_center_iff v_c).mp hv_c
  exact ENat.toNat_le_toNat hed_le hrad_ne

/-- **Confirmation round-trip communication delay bound**: in a finite connected graph `G` with
one-hop delay bound `0 ≤ δT`, for any central node `v_c ∈ G.center` and any nodes `u, w : V`,
the round-trip communication delay `(G.dist v_c u + G.dist v_c w : ℝ) * δT` is bounded above by
`2 * (G.radius.toNat : ℝ) * δT` and by `2 * (G.diam : ℝ) * δT`. -/
theorem confirmationDelayBound {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {v_c : V} (hv_c : v_c ∈ G.center) (u w : V)
    {δT : ℝ} (hδ : 0 ≤ δT) :
    (G.dist v_c u + G.dist v_c w : ℝ) * δT ≤ 2 * (G.radius.toNat : ℝ) * δT ∧
      (G.dist v_c u + G.dist v_c w : ℝ) * δT ≤ 2 * (G.diam : ℝ) * δT := by
  have hu : G.dist v_c u ≤ G.radius.toNat := dist_le_radius_toNat_of_mem_center hG hv_c u
  have hw : G.dist v_c w ≤ G.radius.toNat := dist_le_radius_toNat_of_mem_center hG hv_c w
  have hrad_diam : G.radius.toNat ≤ G.diam :=
    (radius_toNat_le_diam_and_diam_le_two_mul_radius_toNat hG).1
  have hhop_rad : (G.dist v_c u : ℝ) + (G.dist v_c w : ℝ) ≤ 2 * (G.radius.toNat : ℝ) := by
    have hnat : G.dist v_c u + G.dist v_c w ≤ 2 * G.radius.toNat := by omega
    exact_mod_cast hnat
  have hhop_diam : (G.dist v_c u : ℝ) + (G.dist v_c w : ℝ) ≤ 2 * (G.diam : ℝ) := by
    have hnat : G.dist v_c u + G.dist v_c w ≤ 2 * G.diam := by omega
    exact_mod_cast hnat
  exact ⟨mul_le_mul_of_nonneg_right hhop_rad hδ, mul_le_mul_of_nonneg_right hhop_diam hδ⟩

end ConfirmationDelay

/-! ### 2. Dynamic Shortest-Path Stability and Brandes Edge-Dependency Test (Section 4.6) -/

section DynamicShortestPaths

/-- Deleting an edge set `E_d` can only maintain or increase finite shortest-path distance between
vertices `u` and `v` that remain reachable in `G.deleteEdges E_d`. -/
theorem dist_le_dist_deleteEdges {V : Type*} (G : SimpleGraph V) (E_d : Set (Sym2 V))
    {u v : V} (hreach : (G.deleteEdges E_d).Reachable u v) :
    G.dist u v ≤ (G.deleteEdges E_d).dist u v :=
  ENat.toNat_le_toNat (G.edist_le_edist_deleteEdges E_d u v)
    (edist_ne_top_iff_reachable.mpr hreach)

/-- If some shortest `u`--`v` walk in `G` avoids every edge in `E_d`, then deleting `E_d`
preserves both the extended distance `edist u v` and the finite distance `dist u v`. -/
theorem dist_deleteEdges_eq_of_exists_walk_disjoint {V : Type*} (G : SimpleGraph V)
    (E_d : Set (Sym2 V)) {u v : V}
    (h : ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ ∀ e ∈ p.edges, e ∉ E_d) :
    (G.deleteEdges E_d).edist u v = G.edist u v ∧
      (G.deleteEdges E_d).dist u v = G.dist u v := by
  have hed : (G.deleteEdges E_d).edist u v = G.edist u v :=
    (G.edist_deleteEdges_eq_iff E_d u v).mpr (Or.inr h)
  exact ⟨hed, congrArg ENat.toNat hed⟩

/-- Deleting a single edge `e` preserves both `edist u v` and `dist u v` whenever at least one
shortest `u`--`v` walk in `G` avoids `e`. -/
theorem dist_deleteEdges_singleton_eq_of_exists_walk_avoiding {V : Type*} (G : SimpleGraph V)
    (e : Sym2 V) {u v : V}
    (h : ∃ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v ∧ e ∉ p.edges) :
    (G.deleteEdges {e}).edist u v = G.edist u v ∧
      (G.deleteEdges {e}).dist u v = G.dist u v := by
  obtain ⟨p, hlen, havoid⟩ := h
  exact dist_deleteEdges_eq_of_exists_walk_disjoint G {e}
    ⟨p, hlen, fun e' he' hmem ↦ havoid (Set.mem_singleton_iff.mp hmem ▸ he')⟩

/-- **Brandes edge-dependency test**: on a finite vertex type, for reachable vertices `u` and `v`
and an adjacent pair `hab : G.Adj a b`, every shortest `u`--`v` walk traverses `s(a, b)` if and
only if the piecewise Brandes count equals `G.shortestWalkCount u v`. -/
theorem brandes_all_shortest_paths_traverse_edge_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v a b : V} (huv : G.Reachable u v) (hab : G.Adj a b) :
    (∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → s(a, b) ∈ p.edges) ↔
      (if G.edist u a + 1 + G.edist b v = G.edist u v then
        G.shortestWalkCount u a * G.shortestWalkCount b v
      else if G.edist u b + 1 + G.edist a v = G.edist u v then
        G.shortestWalkCount u b * G.shortestWalkCount a v
      else 0) = G.shortestWalkCount u v := by
  classical
  have hlt_iff :
      (∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → s(a, b) ∈ p.edges) ↔
        G.edist u v < (G.deleteEdges {s(a, b)}).edist u v := by
    have hle := G.edist_le_edist_deleteEdges {s(a, b)} u v
    rw [lt_iff_le_and_ne, and_iff_right hle, ne_comm, ne_eq, G.edist_deleteEdges_eq_iff]
    simp only [huv, not_true_eq_false, false_or, Set.mem_singleton_iff, not_exists, not_and,
      not_forall, not_not]
    exact ⟨fun hall p hp ↦ ⟨s(a, b), hall p hp, rfl⟩,
      fun hex p hp ↦ by obtain ⟨e, he, rfl⟩ := hex p hp; exact he⟩
  rw [hlt_iff, G.edist_lt_edist_deleteEdges_singleton_iff huv s(a, b),
    G.shortestWalkCountThroughEdge_eq_ite hab]

/-- Deleting an edge `s(a, b)` (`hab : G.Adj a b`) on a finite graph strictly increases the
extended distance between reachable vertices `u` and `v` if and only if the piecewise Brandes
edge-traversal count equals `G.shortestWalkCount u v`. -/
theorem brandes_edist_lt_deleteEdges_singleton_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v a b : V} (huv : G.Reachable u v) (hab : G.Adj a b) :
    G.edist u v < (G.deleteEdges {s(a, b)}).edist u v ↔
      (if G.edist u a + 1 + G.edist b v = G.edist u v then
        G.shortestWalkCount u a * G.shortestWalkCount b v
      else if G.edist u b + 1 + G.edist a v = G.edist u v then
        G.shortestWalkCount u b * G.shortestWalkCount a v
      else 0) = G.shortestWalkCount u v := by
  rw [G.edist_lt_edist_deleteEdges_singleton_iff huv s(a, b),
    G.shortestWalkCountThroughEdge_eq_ite hab]

/-- Finite-distance (`G.dist`) form of the Brandes edge-dependency test on a finite connected
graph `G`: for `hab : G.Adj a b`, every shortest `u`--`v` walk traverses `s(a, b)` if and only if
the `ℕ`-distance piecewise Brandes count equals `G.shortestWalkCount u v`. -/
theorem brandes_dist_traverse_edge_iff_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (u v : V) {a b : V} (hab : G.Adj a b) :
    (∀ p : G.Walk u v, p.length = G.dist u v → s(a, b) ∈ p.edges) ↔
      (if G.dist u a + 1 + G.dist b v = G.dist u v then
        G.shortestWalkCount u a * G.shortestWalkCount b v
      else if G.dist u b + 1 + G.dist a v = G.dist u v then
        G.shortestWalkCount u b * G.shortestWalkCount a v
      else 0) = G.shortestWalkCount u v := by
  have huv : G.Reachable u v := hG u v
  have hua : G.Reachable u a := hG u a
  have hbv : G.Reachable b v := hG b v
  have hub : G.Reachable u b := hG u b
  have hav : G.Reachable a v := hG a v
  have hwalk :
      (∀ p : G.Walk u v, p.length = G.dist u v → s(a, b) ∈ p.edges) ↔
        (∀ p : G.Walk u v, (p.length : ℕ∞) = G.edist u v → s(a, b) ∈ p.edges) := by
    refine forall_congr' fun p ↦ ?_
    rw [← huv.coe_dist_eq_edist, Nat.cast_inj]
  have hdir1 :
      G.edist u a + 1 + G.edist b v = G.edist u v ↔ G.dist u a + 1 + G.dist b v = G.dist u v := by
    rw [← hua.coe_dist_eq_edist, ← hbv.coe_dist_eq_edist, ← huv.coe_dist_eq_edist]
    exact_mod_cast Iff.rfl
  have hdir2 :
      G.edist u b + 1 + G.edist a v = G.edist u v ↔ G.dist u b + 1 + G.dist a v = G.dist u v := by
    rw [← hub.coe_dist_eq_edist, ← hav.coe_dist_eq_edist, ← huv.coe_dist_eq_edist]
    exact_mod_cast Iff.rfl
  rw [hwalk, brandes_all_shortest_paths_traverse_edge_iff huv hab]
  simp only [hdir1, hdir2]

end DynamicShortestPaths

/-! ### 3. Repaired Eccentricity Stability Criterion and Line 697 Erratum Counterexample -/

section EccentricityStabilityAndErratum

/-- **Repaired eccentricity update criterion**: on a finite vertex type, deleting an edge `e`
leaves `G.eccent u` unchanged if (and only if, by `SimpleGraph.eccent_deleteEdges_singleton_eq_iff`)
every vertex `v` whose shortest `u`--`v` walks all traverse `e` satisfies
`(G.deleteEdges {e}).edist u v ≤ G.eccent u`. -/
theorem eccent_deleteEdges_singleton_eq_of_forall_affected_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) (u : V)
    (h : ∀ v, G.shortestWalkCountThroughEdge u v e = G.shortestWalkCount u v →
      (G.deleteEdges {e}).edist u v ≤ G.eccent u) :
    (G.deleteEdges {e}).eccent u = G.eccent u :=
  (G.eccent_deleteEdges_singleton_eq_iff e u).mpr h

/-- In particular, if no vertex `v` has all its shortest `u`--`v` walks traversing `e` (i.e.,
`G.shortestWalkCountThroughEdge u v e < G.shortestWalkCount u v` for every `v`, which forces
`0 < G.shortestWalkCount u v` and hence connectivity from `u`), then
`(G.deleteEdges {e}).eccent u = G.eccent u`. -/
theorem eccent_deleteEdges_singleton_eq_of_forall_lt {V : Type*} [Finite V]
    (G : SimpleGraph V) (e : Sym2 V) (u : V)
    (h : ∀ v, G.shortestWalkCountThroughEdge u v e < G.shortestWalkCount u v) :
    (G.deleteEdges {e}).eccent u = G.eccent u :=
  eccent_deleteEdges_singleton_eq_of_forall_affected_le G e u fun v heq ↦
    absurd heq (h v).ne

private lemma cycleGraph_four_deleteEdges_zero_three_eq_pathGraph :
    (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)} = pathGraph 4 := by
  ext u v
  fin_cases u <;> fin_cases v <;> decide

/-- **Erratum counterexample (Section 4.6, line 697)**: on the finite connected $4$-cycle
`cycleGraph 4` (`Fin 4`), `e = s(0, 3)` is an edge whose deletion leaves the graph connected
(yielding `pathGraph 4`), and every pre-deletion farthest vertex from `u = 0` (uniquely `v = 2`,
at distance `2`) retains unchanged distance `(G.deleteEdges {e}).edist 0 v = G.edist 0 v`, yet
`((cycleGraph 4).deleteEdges {s(0, 3)}).eccent 0 = 3 ≠ 2 = (cycleGraph 4).eccent 0`. -/
theorem erratum_farthest_unaffected_eccent_counterexample :
    (cycleGraph 4).Connected ∧
      s((0 : Fin 4), 3) ∈ (cycleGraph 4).edgeSet ∧
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).Connected ∧
      (∀ v : Fin 4, (cycleGraph 4).edist 0 v = (cycleGraph 4).eccent 0 ↔ v = 2) ∧
      (∀ v : Fin 4, (cycleGraph 4).edist 0 v = (cycleGraph 4).eccent 0 →
        ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).edist 0 v =
          (cycleGraph 4).edist 0 v) ∧
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).eccent 0 = 3 ∧
      (cycleGraph 4).eccent (0 : Fin 4) = 2 ∧
      ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).eccent 0 ≠
        (cycleGraph 4).eccent 0 := by
  refine ⟨connected_cycleGraph_add_one, by decide, ?_,
    edist_eq_eccent_cycleGraph_four_zero_iff, fun v hv ↦ ?_,
    eccent_deleteEdges_cycleGraph_four_zero_three, eccent_cycleGraph_four_zero, ?_⟩
  · rw [cycleGraph_four_deleteEdges_zero_three_eq_pathGraph]
    exact connected_pathGraph_add_one 3
  · rw [(edist_eq_eccent_cycleGraph_four_zero_iff v).mp hv]
    exact edist_deleteEdges_cycleGraph_four_zero_three_preserve_two
  · rw [eccent_deleteEdges_cycleGraph_four_zero_three, eccent_cycleGraph_four_zero]
    decide

/-- Diagnostic explanation of the `cycleGraph 4` counterexample via the repaired Brandes criterion:
the non-farthest vertex `v = 3` (pre-deletion distance `1 < 2`) has its unique shortest path from
`0` traversing `s(0, 3)`, so deleting `s(0, 3)` raises `edist 0 3` to `3 > 2 = eccent 0`. -/
theorem erratum_cycleGraph_four_affected_nonfarthest :
    (cycleGraph 4).edist (0 : Fin 4) 3 < (cycleGraph 4).eccent 0 ∧
      (cycleGraph 4).shortestWalkCountThroughEdge (0 : Fin 4) 3 s(0, 3) =
        (cycleGraph 4).shortestWalkCount 0 3 ∧
      (cycleGraph 4).eccent (0 : Fin 4) <
        ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).edist 0 3 := by
  have hadj03 : (cycleGraph 4).Adj (0 : Fin 4) 3 := by decide
  have hcount : (cycleGraph 4).shortestWalkCount (0 : Fin 4) 3 = 1 :=
    shortestWalkCount_of_adj hadj03
  have hthru :
      (cycleGraph 4).shortestWalkCountThroughEdge (0 : Fin 4) 3 s(0, 3) = 1 := by
    have hdir : (cycleGraph 4).edist (0 : Fin 4) 0 + 1 + (cycleGraph 4).edist 3 3 =
        (cycleGraph 4).edist 0 3 := by
      rw [edist_self, edist_self, edist_eq_one_iff_adj.mpr hadj03]
      rfl
    rw [shortestWalkCountThroughEdge_eq_mul_of_edist_eq hadj03 hdir,
      shortestWalkCount_self, shortestWalkCount_self, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [edist_eq_one_iff_adj.mpr hadj03, eccent_cycleGraph_four_zero]
    decide
  · rw [hthru, hcount]
  · rw [eccent_cycleGraph_four_zero, edist_deleteEdges_cycleGraph_four_zero_three_three]
    decide

end EccentricityStabilityAndErratum

/-! ### 4. Re-Elected Central Node Existence, Optimality, and Shift Witness -/

section CentralNodeReelection

/-- **Re-elected central node existence and optimality**: when the post-reconfiguration graph `G'`
on a finite vertex type is connected, there exists a central node `v' ∈ G'.center` minimizing the
finite eccentricity `(G'.eccent ·).toNat` over all vertices `w : V`. -/
theorem exists_reconfig_centralNode {V : Type*} [Finite V] {G' : SimpleGraph V}
    (hG' : G'.Connected) :
    ∃ v' ∈ G'.center, ∀ w : V, (G'.eccent v').toNat ≤ (G'.eccent w).toNat := by
  obtain ⟨v', hv', -, hmin⟩ := exists_centralNode_toNat hG'
  exact ⟨v', hv', hmin⟩

private lemma edist_cycleGraph_four_one_three : (cycleGraph 4).edist (1 : Fin 4) 3 = 2 := by
  refine edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨0, ?_⟩⟩
  exact (cycleGraph 4).mem_commonNeighbors.mpr ⟨by decide, by decide⟩

private lemma eccent_cycleGraph_four_all (v : Fin 4) : (cycleGraph 4).eccent v = 2 := by
  have h20 : (cycleGraph 4).edist (2 : Fin 4) 0 = 2 := by
    rw [edist_comm]; exact edist_cycleGraph_four_zero_two
  have h31 : (cycleGraph 4).edist (3 : Fin 4) 1 = 2 := by
    rw [edist_comm]; exact edist_cycleGraph_four_one_three
  fin_cases v
  · exact eccent_cycleGraph_four_zero
  · refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_)
      (edist_cycleGraph_four_one_three ▸ edist_le_eccent)
    fin_cases w
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · exact edist_cycleGraph_four_one_three.le
  · refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) (h20 ▸ edist_le_eccent)
    fin_cases w
    · exact h20.le
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
  · refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) (h31 ▸ edist_le_eccent)
    fin_cases w
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · exact h31.le
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp

private lemma eccent_pathGraph_four (v : Fin 4) :
    (pathGraph 4).eccent v = if v = 1 ∨ v = 2 then 2 else 3 := by
  have h03 : (pathGraph 4).edist (0 : Fin 4) 3 = 3 := by
    rw [← cycleGraph_four_deleteEdges_zero_three_eq_pathGraph]
    exact edist_deleteEdges_cycleGraph_four_zero_three_three
  have h30 : (pathGraph 4).edist (3 : Fin 4) 0 = 3 := by
    rw [edist_comm]; exact h03
  have h02 : (pathGraph 4).edist (0 : Fin 4) 2 = 2 := by
    rw [← cycleGraph_four_deleteEdges_zero_three_eq_pathGraph]
    exact edist_deleteEdges_cycleGraph_four_zero_three_preserve_two.trans
      edist_cycleGraph_four_zero_two
  have h20 : (pathGraph 4).edist (2 : Fin 4) 0 = 2 := by
    rw [edist_comm]; exact h02
  have h13 : (pathGraph 4).edist (1 : Fin 4) 3 = 2 := edist_eq_two_iff.mpr
    ⟨by decide, by decide, ⟨2, (pathGraph 4).mem_commonNeighbors.mpr ⟨by decide, by decide⟩⟩⟩
  have h31 : (pathGraph 4).edist (3 : Fin 4) 1 = 2 := by
    rw [edist_comm]; exact h13
  fin_cases v
  · rw [← cycleGraph_four_deleteEdges_zero_three_eq_pathGraph]
    simpa [Fin.isValue] using eccent_deleteEdges_cycleGraph_four_zero_three
  · refine Eq.trans (b := 2) ?_ (by decide)
    change (pathGraph 4).eccent 1 = 2
    refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) (h13 ▸ edist_le_eccent)
    fin_cases w
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · exact h13.le
  · refine Eq.trans (b := 2) ?_ (by decide)
    change (pathGraph 4).eccent 2 = 2
    refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) (h20 ▸ edist_le_eccent)
    fin_cases w
    · exact h20.le
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
  · refine Eq.trans (b := 3) ?_ (by decide)
    change (pathGraph 4).eccent 3 = 3
    refine le_antisymm (eccent_le_iff _ _ |>.mpr fun w ↦ ?_) (h30 ▸ edist_le_eccent)
    fin_cases w
    · exact h30.le
    · exact h31.trans_le (by decide)
    · exact (edist_eq_one_iff_adj.mpr (by decide)).trans_le (by decide)
    · simp

/-- **Concrete central-node shift witness**: deleting `s(0, 3)` from `cycleGraph 4` produces
`G' = pathGraph 4` (`0-1-2-3`), shifting the set of central nodes from `Set.univ` (containing the
initial central node `0`) to `{1, 2}`: `0` is no longer central (`0 ∉ G'.center`), while the
re-elected central nodes `1, 2 ∈ G'.center` retain radius `2 < 3 = G'.diam` and minimize
eccentricity over `Fin 4`. -/
theorem cycleGraph_four_deleteEdges_centralNode_shift :
    let G' := (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}
    G' = pathGraph 4 ∧
      G'.Connected ∧
      (0 : Fin 4) ∈ (cycleGraph 4).center ∧
      G'.center = ({1, 2} : Set (Fin 4)) ∧
      (0 : Fin 4) ∉ G'.center ∧
      G'.radius.toNat = 2 ∧
      G'.diam = 3 ∧
      ∀ v' ∈ G'.center, v' ≠ 0 ∧ (G'.eccent v').toNat = 2 ∧
        ∀ w : Fin 4, (G'.eccent v').toNat ≤ (G'.eccent w).toNat := by
  intro G'
  have hG'eq : G' = pathGraph 4 := cycleGraph_four_deleteEdges_zero_three_eq_pathGraph
  have hG'conn : G'.Connected := by
    rw [hG'eq]
    exact connected_pathGraph_add_one 3
  have hrad_c4 : (cycleGraph 4).radius = 2 := by
    refine le_antisymm
      ((cycleGraph 4).radius_le_eccent (u := 0) |>.trans_eq (eccent_cycleGraph_four_all 0)) ?_
    refine le_iInf fun v ↦ ?_
    rw [eccent_cycleGraph_four_all v]
  have h0_c4 : (0 : Fin 4) ∈ (cycleGraph 4).center := by
    rw [mem_center_iff, eccent_cycleGraph_four_all, hrad_c4]
  have hrad_G' : G'.radius = 2 := by
    rw [hG'eq]
    refine le_antisymm
      (((pathGraph 4).radius_le_eccent (u := 1)).trans_eq ?_) ?_
    · simp [eccent_pathGraph_four 1]
    · refine le_iInf fun v ↦ ?_
      rw [eccent_pathGraph_four v]
      split_ifs <;> decide
  have hcenter_G' : G'.center = ({1, 2} : Set (Fin 4)) := by
    ext v
    rw [mem_center_iff, hrad_G', hG'eq, eccent_pathGraph_four v]
    fin_cases v <;> decide
  have hdiam_G' : G'.diam = 3 := by
    have hed_G' : G'.ediam = 3 := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun v ↦ ?_
        rw [hG'eq, eccent_pathGraph_four v]
        split_ifs <;> decide
      · calc (3 : ℕ∞) = G'.eccent 0 := eccent_deleteEdges_cycleGraph_four_zero_three.symm
          _ ≤ G'.ediam := G'.eccent_le_ediam
    rw [diam, hed_G']
    rfl
  refine ⟨hG'eq, hG'conn, h0_c4, hcenter_G', ?_, ?_, hdiam_G', fun v' hv' ↦ ?_⟩
  · rw [hcenter_G']
    decide
  · rw [hrad_G']
    rfl
  · have hmem : v' = 1 ∨ v' = 2 := by simpa [hcenter_G'] using hv'
    refine ⟨?_, ?_, fun w ↦ ?_⟩
    · rcases hmem with rfl | rfl <;> decide
    · rw [(G'.mem_center_iff v').mp hv', hrad_G']
      rfl
    · rw [(G'.mem_center_iff v').mp hv', hrad_G']
      have hw : G'.radius ≤ G'.eccent w := G'.radius_le_eccent
      rw [hrad_G'] at hw
      have hw_ne : G'.eccent w ≠ ⊤ := by
        obtain ⟨u, hu⟩ := G'.exists_edist_eq_eccent_of_finite w
        exact hu ▸ edist_ne_top_iff_reachable.mpr (hG'conn w u)
      exact ENat.toNat_le_toNat hw hw_ne

/-- **Confirmation-delay witness under central-node re-election**: in
`G' = (cycleGraph 4).deleteEdges {s(0, 3)}` (`pathGraph 4`) with `0 < δT`, the re-elected central
node `1 ∈ G'.center` keeps every confirmation round-trip delay at most
`2 * G'.radius.toNat * δT = 4 * δT < 6 * δT = 2 * G'.diam * δT`, whereas keeping the stale central
node `0` would incur `6 * δT > 2 * G'.radius.toNat * δT` on the round trip to `3`. -/
theorem confirmationDelayBound_reconfig_witness {δT : ℝ} (hδ : 0 < δT) :
    let G' := (cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}
    (∀ u w : Fin 4,
      (G'.dist 1 u + G'.dist 1 w : ℝ) * δT ≤ 2 * (G'.radius.toNat : ℝ) * δT ∧
        2 * (G'.radius.toNat : ℝ) * δT < 2 * (G'.diam : ℝ) * δT) ∧
      2 * (G'.radius.toNat : ℝ) * δT < (G'.dist 0 3 + G'.dist 0 3 : ℝ) * δT := by
  intro G'
  obtain ⟨-, hG'conn, -, hcenter, -, hrad, hdiam, -⟩ :=
    cycleGraph_four_deleteEdges_centralNode_shift
  have h1c : (1 : Fin 4) ∈ G'.center := by rw [hcenter]; simp
  have h03 : G'.dist (0 : Fin 4) 3 = 3 := by
    change ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 3)}).dist 0 3 = 3
    rw [SimpleGraph.dist, edist_deleteEdges_cycleGraph_four_zero_three_three]
    rfl
  refine ⟨fun u w ↦ ⟨(confirmationDelayBound hG'conn h1c u w hδ.le).1, ?_⟩, ?_⟩
  · rw [hrad, hdiam]
    push_cast
    linarith
  · rw [hrad, h03]
    push_cast
    linarith

end CentralNodeReelection

end Papers.arxiv_2603_13529
