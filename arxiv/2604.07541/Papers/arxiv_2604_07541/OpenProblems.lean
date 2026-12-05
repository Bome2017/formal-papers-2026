module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pjotr Buys, "Density of reliability roots
   of simple graphs in the unit disk", arXiv:2604.07541, https://arxiv.org/abs/2604.07541.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Reliability.Basic
public import PaperLib.Combinatorics.Reliability.CycleGadget
public import PaperLib.Combinatorics.Reliability.RealRoots
public import PaperLib.Combinatorics.Reliability.Subdivision
public import PaperLib.Combinatorics.Reliability.Substitution
public import Papers.arxiv_2604_07541.Main

import Papers.arxiv_2604_07541.CompleteGraph

/-!
# Open Problems on Reliability Roots

This module formalizes Section 4 of Pjotr Buys, *Density of reliability roots of simple graphs in
the unit disk* (`arXiv:2604.07541`), in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Section 4.1 investigates the complex roots of the complete-graph reliability polynomial `R(Kₙ; q)`.
From the uniform convergence `R(Kₙ; q) → 1` on compact subsets of the open unit disk, every closed
disk `Metric.closedBall (0 : ℂ) ρ` (`ρ < 1`) is zero-free for all sufficiently large `n`. Thus an
affirmative answer to `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk` forces all roots
`q ≠ 1` of `R(Kₙ; q)` to approach the unit circle as `n → ∞`. The unconditional small-`n` bounds
(`1 ≤ n ≤ 3`) and `4 ≤ n` reduction from `PaperLib.Combinatorics.Reliability.RealRoots` are
exposed via public import.

Section 4.2 investigates whether the closures of simple-graph and multigraph reliability roots
coincide in `ℂ` (`SimpleGraph.ReliabilityRootClosureSimpleEqMulti`). Although `Z_simple ⊂ Z_multi`
is strict (witnessed at `-1` by even banana multigraphs `K_2^{‖n}` and the Brown--DeGagné theorem),
the real-axis closures coincide as `[-1, 0] ∪ {1}`. Subdividing every edge of a connected loopless
multigraph `G` by `P₃` yields a connected simple graph `G[P₃]` satisfying
`R(G[P₃]; q) = (1 - q ^ 2) ^ |E(G)| * R(G; 2q / (1 + q))` (`q ≠ -1`), so the Möbius
transformation `q₀ ↦ q₀ / (2 - q₀)` maps `Graph.reliabilityRootSetMulti` into
`SimpleGraph.reliabilityRootSetSimple` and sends density of `Graph.reliabilityRootSetMulti` in `ℂ`
to density of `SimpleGraph.reliabilityRootSetSimple` in `ℂ` and
`SimpleGraph.ReliabilityRootClosureSimpleEqMulti`.

Two external or informal remarks from Section 4 are not formalized in this module:
* the Bencs--Piombi--Regts bounded-vs-dense dichotomy (`arXiv:2512.11504`, Prop. 1.3), stating
  that either `Graph.reliabilityRootSetMulti` is bounded or
  `closure Graph.reliabilityRootSetMulti = Set.univ`;
* the informal follow-up question asking whether the zero-counting measures of `R(Kₙ; ·)` converge
  weakly to the uniform measure on the unit circle.

## Main declarations

* `Papers.arxiv_2604_07541.eventually_completeGraph_reliability_ne_zero_on_closedBall`:
  eventual nonvanishing of `R(Kₙ; q)` on `Metric.closedBall (0 : ℂ) ρ` for any `ρ < 1`.
* `Papers.arxiv_2604_07541.completeGraph_roots_approach_unitCircle_of_question4_1`,
  `Papers.arxiv_2604_07541.completeGraph_roots_dist_unitCircle_lt_of_question4_1`:
  conditional accumulation of roots `q ≠ 1` of `R(Kₙ; q)` toward the unit circle under
  `SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk`.
* `Papers.arxiv_2604_07541.banana_even_connected`,
  `Papers.arxiv_2604_07541.banana_even_reliability_neg_one`,
  `Papers.arxiv_2604_07541.neg_one_mem_reliabilityRootSetMulti_of_even_banana`,
  `Papers.arxiv_2604_07541.simpleGraph_reliability_neg_one_ne_zero`,
  `Papers.arxiv_2604_07541.neg_one_mem_reliabilityRootSetMulti_sdiff_simple`:
  separation of `Z_simple` and `Z_multi` at `q = -1`.
* `Papers.arxiv_2604_07541.closure_realReliabilityRootSetSimple_eq_multi`,
  `Papers.arxiv_2604_07541.closure_reliabilityRootSetMulti_inter_ofReal_eq`,
  `Papers.arxiv_2604_07541.closure_reliabilityRootSetSimple_inter_ofReal_eq_multi`:
  coincidence of the real-axis root closures `[-1, 0] ∪ {1}`.
* `Papers.arxiv_2604_07541.subdivide_pathThree_simple_connected`,
  `Papers.arxiv_2604_07541.reliability_subdivide_pathThree`,
  `Papers.arxiv_2604_07541.reliability_subdivide_pathThree_toSimpleGraph`,
  `Papers.arxiv_2604_07541.subdivision_mem_reliabilityRootSetSimple_of_mem_multi`,
  `Papers.arxiv_2604_07541.closure_eq_univ_and_question4_2_of_closure_multi_eq_univ`:
  `P₃`-subdivision formula, Möbius root transport, and reduction of closure density.

## Source correspondence

Corresponds to Section 4 of `main.tex`:

* Section 4.1:
  `eventually_completeGraph_reliability_ne_zero_on_closedBall`,
  `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_one` (from `RealRoots.lean`),
  `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_two` (from `RealRoots.lean`),
  `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_three` (from `RealRoots.lean`),
  `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_of_le_three` (from `RealRoots.lean`),
  `SimpleGraph.completeGraphReliabilityRootsInUnitDisk_iff_four_le` (from `RealRoots.lean`),
  `completeGraph_roots_approach_unitCircle_of_question4_1`,
  `completeGraph_roots_dist_unitCircle_lt_of_question4_1`.
* Section 4.2 (multigraph separation, real-closure coincidence, second open question, and
  subdivision identity):
  `banana_even_connected`, `banana_even_reliability_neg_one`,
  `neg_one_mem_reliabilityRootSetMulti_of_even_banana`,
  `simpleGraph_reliability_neg_one_ne_zero`, `neg_one_mem_reliabilityRootSetMulti_sdiff_simple`,
  `SimpleGraph.reliabilityRootSetSimple_ssubset_multi` (from `RealRoots.lean`),
  `closure_realReliabilityRootSetSimple_eq_multi`,
  `closure_reliabilityRootSetMulti_inter_ofReal_eq`,
  `closure_reliabilityRootSetSimple_inter_ofReal_eq_multi`,
  `subdivide_pathThree_simple_connected`, `reliability_subdivide_pathThree`,
  `reliability_subdivide_pathThree_toSimpleGraph`,
  `subdivision_mem_reliabilityRootSetSimple_of_mem_multi`,
  `closure_eq_univ_and_question4_2_of_closure_multi_eq_univ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_07541

open Set Filter Metric
open scoped Graph Graph.Reliability

section CompleteGraphZeros

/-- For every radius `ρ < 1`, the closed disk `Metric.closedBall (0 : ℂ) ρ` contains no zeros of
`R(Kₙ; ·)` for all sufficiently large `n`. -/
theorem eventually_completeGraph_reliability_ne_zero_on_closedBall {ρ : ℝ} (hρ : ρ < 1) :
    ∀ᶠ n in Filter.atTop,
      ∀ q ∈ Metric.closedBall (0 : ℂ) ρ, (⊤ : SimpleGraph (Fin n)).reliability q ≠ 0 := by
  have hlim := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_completeGraph_reliability_closedBall hρ) 1 one_pos
  filter_upwards [hlim] with n hn q hq hzero
  have hlt := hn q hq
  rw [hzero, dist_zero_right, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Assuming that all non-unit reliability roots of complete graphs lie inside the open unit disk,
every root `q ≠ 1` of `R(Kₙ; q)` approaches the unit circle as `n → ∞`, satisfying
`1 - ε < ‖q‖ < 1` for all sufficiently large `n`. -/
theorem completeGraph_roots_approach_unitCircle_of_question4_1
    (hQ : SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ q : ℂ, q ≠ 1 →
      (⊤ : SimpleGraph (Fin n)).reliability q = 0 → 1 - ε < ‖q‖ ∧ ‖q‖ < 1 := by
  have hne := eventually_completeGraph_reliability_ne_zero_on_closedBall
    (show 1 - ε < 1 by linarith)
  filter_upwards [eventually_ge_atTop 1, hne] with n hn1 hnzero q hq1 hq0
  refine ⟨?_, (SimpleGraph.completeGraphReliabilityRootsInUnitDisk_def.mp hQ) n hn1 q hq1 hq0⟩
  by_contra hle
  push Not at hle
  exact hnzero q (by simpa [Metric.mem_closedBall, dist_zero_right] using hle) hq0

/-- Distance formulation of `completeGraph_roots_approach_unitCircle_of_question4_1`: assuming
`SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk`, every root `q ≠ 1` of `R(Kₙ; q)` satisfies
`dist ‖q‖ 1 < ε` for all sufficiently large `n`. -/
theorem completeGraph_roots_dist_unitCircle_lt_of_question4_1
    (hQ : SimpleGraph.CompleteGraphReliabilityRootsInUnitDisk) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ q : ℂ, q ≠ 1 →
      (⊤ : SimpleGraph (Fin n)).reliability q = 0 → dist ‖q‖ 1 < ε := by
  filter_upwards [completeGraph_roots_approach_unitCircle_of_question4_1 hQ hε] with n hn q hq1 hq0
  obtain ⟨hlo, hhi⟩ := hn q hq1 hq0
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hhi)]
  linarith

end CompleteGraphZeros

section ClosureComparisonAndSubdivision

/-- For every `n ≥ 2`, the two-vertex parallel-edge multigraph `K_2^{‖n}` is connected. -/
theorem banana_even_connected {n : ℕ} (hn : 2 ≤ n) :
    (Graph.banana (0 : Fin 2) 1 (Finset.range n : Set ℕ)).Connected :=
  Graph.componentCount_eq_one_iff.mp
    (Graph.componentCount_banana ⟨0, by simp only [Finset.mem_coe, Finset.mem_range]; omega⟩)

/-- For every even natural number `n`, the reliability polynomial of the parallel-edge multigraph
`K_2^{‖n}` vanishes at `q = -1`. -/
theorem banana_even_reliability_neg_one {n : ℕ} (heven : Even n) :
    (Graph.banana (0 : Fin 2) 1 (Finset.range n : Set ℕ)).reliability (-1 : ℂ) = 0 := by
  have hncard : (Finset.range n : Set ℕ).ncard = n := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  have hpoly := Graph.reliabilityPoly_banana (α := Fin 2) (β := ℕ)
    (by decide : (0 : Fin 2) ≠ 1) (F := (Finset.range n : Set ℕ))
  rw [hncard] at hpoly
  rw [Graph.reliability_def, hpoly]
  simp [heven.neg_one_pow]

/-- Every even parallel-edge multigraph `K_2^{‖n}` (`n ≥ 2`) witnesses
`(-1 : ℂ) ∈ Graph.reliabilityRootSetMulti`. -/
theorem neg_one_mem_reliabilityRootSetMulti_of_even_banana {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (-1 : ℂ) ∈ Graph.reliabilityRootSetMulti :=
  Graph.mem_reliabilityRootSetMulti_of_graph (banana_even_connected hn)
    (banana_even_reliability_neg_one heven)

/-- By the Brown--DeGagné theorem, `-1` is never a complex reliability root of a connected finite
simple graph. -/
theorem simpleGraph_reliability_neg_one_ne_zero {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.reliability (-1 : ℂ) ≠ 0 :=
  hG.reliability_neg_one_ne_zero

/-- The root `-1` separates the multigraph and simple-graph reliability root sets:
`(-1 : ℂ) ∈ Graph.reliabilityRootSetMulti \ SimpleGraph.reliabilityRootSetSimple`. -/
theorem neg_one_mem_reliabilityRootSetMulti_sdiff_simple :
    (-1 : ℂ) ∈ Graph.reliabilityRootSetMulti \ SimpleGraph.reliabilityRootSetSimple := by
  refine ⟨neg_one_mem_reliabilityRootSetMulti_of_even_banana (n := 2) le_rfl even_two, ?_⟩
  intro hmem
  rw [SimpleGraph.reliabilityRootSetSimple_def] at hmem
  obtain ⟨V, _, G, hG, hGq⟩ := hmem
  exact simpleGraph_reliability_neg_one_ne_zero hG hGq

/-- The closures of the real reliability roots of connected finite simple graphs and of connected
finite-edge multigraphs both equal `[-1, 0] ∪ {1}`. -/
theorem closure_realReliabilityRootSetSimple_eq_multi :
    closure realReliabilityRootSetSimple = closure realReliabilityRootSetMulti ∧
      closure realReliabilityRootSetMulti = Set.Icc (-1 : ℝ) 0 ∪ {1} := by
  have hsub : realReliabilityRootSetSimple ⊆ realReliabilityRootSetMulti := fun q hq ↦
    (ofReal_mem_reliabilityRootSetMulti_iff q).mp
      (SimpleGraph.reliabilityRootSetSimple_subset_multi
        ((ofReal_mem_reliabilityRootSetSimple_iff q).mpr hq))
  have hMulti : closure realReliabilityRootSetMulti = Set.Icc (-1 : ℝ) 0 ∪ {1} := by
    refine Set.Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ (isClosed_Icc.union isClosed_singleton)
      exact realReliabilityRootSetMulti_subset.trans
        (Set.union_subset_union_left _ Set.Ico_subset_Icc_self)
    · exact thmMain_real.2.symm.subset.trans (closure_mono hsub)
  exact ⟨thmMain_real.2.trans hMulti.symm, hMulti⟩

/-- The closure of the real multigraph reliability roots embedded in `ℂ` is
`Complex.ofReal '' ([-1, 0] ∪ {1})`. -/
theorem closure_reliabilityRootSetMulti_inter_ofReal_eq :
    closure (Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal) =
      Complex.ofReal '' (Set.Icc (-1 : ℝ) 0 ∪ {1}) := by
  have himg : Complex.ofReal '' realReliabilityRootSetMulti =
      Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ ⟨(ofReal_mem_reliabilityRootSetMulti_iff x).mpr hx, x, rfl⟩,
      fun ⟨hz, x, hx⟩ ↦ ⟨x, (ofReal_mem_reliabilityRootSetMulti_iff x).mp (hx.symm ▸ hz), hx⟩⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_
      ((isCompact_Icc.union isCompact_singleton).image Complex.continuous_ofReal).isClosed
    exact Graph.reliabilityRootSetMulti_inter_ofReal_subset.trans
      (Set.image_mono (Set.union_subset_union_left _ Set.Ico_subset_Icc_self))
  · rw [← closure_realReliabilityRootSetSimple_eq_multi.2, ← himg]
    exact image_closure_subset_closure_image Complex.continuous_ofReal

/-- Complex-embedded coincidence of the real-axis reliability root closures of simple graphs and
multigraphs. -/
theorem closure_reliabilityRootSetSimple_inter_ofReal_eq_multi :
    closure (SimpleGraph.reliabilityRootSetSimple ∩ Set.range Complex.ofReal) =
      closure (Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal) ∧
      closure (Graph.reliabilityRootSetMulti ∩ Set.range Complex.ofReal) =
        Complex.ofReal '' (Set.Icc (-1 : ℝ) 0 ∪ {1}) :=
  ⟨closure_reliabilityRootSetSimple_inter_ofReal_eq.trans
      closure_reliabilityRootSetMulti_inter_ofReal_eq.symm,
    closure_reliabilityRootSetMulti_inter_ofReal_eq⟩

/-- Subdividing every edge of a connected loopless multigraph `G` by the three-vertex path `P₃`
yields a connected simple multigraph `G[P₃]` whose underlying simple graph is connected. -/
theorem subdivide_pathThree_simple_connected {α : Type*} {β : Type*}
    {G : Graph α β} [G.Loopless] (hG : G.Connected) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).Simple ∧
      (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).Connected ∧
      (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst
        hdir).toSimpleGraph.Connected := by
  have hsimp := G.edgeSubst_pathGraph_three_simple src dst hdir
  have hP3conn : (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)).Connected := by
    rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_ofSimpleGraph,
      SimpleGraph.card_connectedComponent_eq_one_iff]
    exact SimpleGraph.connected_pathGraph_add_one 2
  have hconn := G.edgeSubst_connected hG hP3conn (by decide : (0 : Fin 3) ≠ 2)
    (by simp) (by simp) src dst hdir
  exact ⟨hsimp, hconn, Graph.connected_iff_toSimpleGraph_connected.mp hconn⟩

/-- Rational reliability identity for `P₃`-subdivision: for any finite-edge multigraph `G` with
`V(G).Nonempty`, any edge orientation `(src, dst)`, any field `K`, and any `q : K` with
`1 + q ≠ 0`, `R(G[P₃]; q) = (1 - q ^ 2) ^ |E(G)| * R(G; 2q / (1 + q))`. -/
theorem reliability_subdivide_pathThree {α : Type*} {β : Type*}
    {G : Graph α β} [Finite E(G)] (hG : V(G).Nonempty) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {K : Type*} [Field K] (q : K) (hq : 1 + q ≠ 0) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir).reliability q =
      (1 - q ^ 2) ^ E(G).ncard * G.reliability (2 * q / (1 + q)) :=
  G.reliability_edgeSubst_pathGraph_three hG src dst hdir q hq

/-- Underlying simple-graph form of `reliability_subdivide_pathThree` when `G` is loopless and
connected. -/
theorem reliability_subdivide_pathThree_toSimpleGraph {α : Type*} {β : Type*}
    {G : Graph α β} [G.Loopless] [Finite E(G)] (hG : G.Connected) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    [Finite V(G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst hdir)]
    {K : Type*} [Field K] (q : K) (hq : 1 + q ≠ 0) :
    (G.edgeSubst (Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)) 0 2 src dst
        hdir).toSimpleGraph.reliability q =
      (1 - q ^ 2) ^ E(G).ncard * G.reliability (2 * q / (1 + q)) := by
  have hsimp := G.edgeSubst_pathGraph_three_simple src dst hdir
  rw [Graph.Simple.toSimpleGraph_reliability_eq _ q]
  exact G.reliability_edgeSubst_pathGraph_three hG.nonempty src dst hdir q hq

/-- Möbius root transport under `P₃`-subdivision: if `q₀ ∈ Graph.reliabilityRootSetMulti`, then
`q₀ ≠ 2` and `q₀ / (2 - q₀) ∈ SimpleGraph.reliabilityRootSetSimple`. -/
theorem subdivision_mem_reliabilityRootSetSimple_of_mem_multi {q₀ : ℂ}
    (hq₀ : q₀ ∈ Graph.reliabilityRootSetMulti) :
    q₀ ≠ 2 ∧ q₀ / (2 - q₀) ∈ SimpleGraph.reliabilityRootSetSimple :=
  ⟨fun h ↦ Graph.two_notMem_reliabilityRootSetMulti (h ▸ hq₀),
    SimpleGraph.subdivision_mem_reliabilityRootSetSimple_of_mem_multi hq₀⟩

/-- Unconditional Möbius reduction for the closure problem: if `Graph.reliabilityRootSetMulti` is
dense in `ℂ`, then `SimpleGraph.reliabilityRootSetSimple` is also dense in `ℂ` and
`SimpleGraph.ReliabilityRootClosureSimpleEqMulti` holds. -/
theorem closure_eq_univ_and_question4_2_of_closure_multi_eq_univ
    (hmulti : closure Graph.reliabilityRootSetMulti = Set.univ) :
    closure SimpleGraph.reliabilityRootSetSimple = Set.univ ∧
      SimpleGraph.ReliabilityRootClosureSimpleEqMulti :=
  ⟨SimpleGraph.closure_reliabilityRootSetSimple_eq_univ_of_closure_multi hmulti,
    SimpleGraph.reliabilityRootClosureSimpleEqMulti_of_closure_multi_eq_univ hmulti⟩

end ClosureComparisonAndSubdivision

end Papers.arxiv_2604_07541

end
