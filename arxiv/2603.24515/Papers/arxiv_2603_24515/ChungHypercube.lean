module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Eion Mulrenin, Cosmin
   Pohoata, "Two counterexamples to a conjecture about even cycles", arXiv:2603.24515 (v1),
   https://arxiv.org/abs/2603.24515v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Relative Extremal Numbers, Verstraëte's Conjecture, and Chung's Hypercube Bound

This module develops under standard Lean axioms the foundational extremal-graph-theoretic API
and the classical hypercube upper bound used in Conlon, Mulrenin, and Pohoata's disproof of
Verstraëte's even-cycle conjecture:

1. **Relative / host extremal number $\mathrm{ex}(G, H)$ and `Subgraph` cycle bridges**:
   `relativeExtremalNumber G H` maximizes `#F.edgeFinset` over `H`-free spanning subgraphs
   `F ≤ G`, accompanied by complete supremum, monotonicity, isomorphism, complete-host
   specialization (`relativeExtremalNumber (⊤ : SimpleGraph (Fin n)) H = extremalNumber n H`),
   and `SimpleGraph.Subgraph` cycle-containment bridges.
2. **Verstraëte's even-cycle conjecture**:
   `VerstraeteEvenCyclePairProp ℓ k` and `VerstraeteEvenCycleConjecture`, together with
   equivalences across arbitrary finite vertex types, `relativeExtremalNumber`, and
   `SimpleGraph.Subgraph`.
3. **Chung's $C_8$-free hypercube bound**:
   for any `C_8`-free subgraph `G ≤ SimpleGraph.hypercubeGraph n`, the coordinate auxiliary graphs
   `hypercubeAuxGraph G x` on `Fin n` are `C_4`-free, double-count cherries of `G`, and combine
   with Cauchy–Schwarz and Reiman's $C_4$ bound to yield
   $$\mathrm{ex}(Q_n, C_8) \le \frac{5}{2} n^{-1/4} |E(Q_n)| = O\bigl(n^{-1/4} |E(Q_n)|\bigr)
     = o\bigl(|E(Q_n)|\bigr).$$

## Main declarations

* `Papers.arxiv_2603_24515.relativeExtremalNumber`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_def`,
  `Papers.arxiv_2603_24515.card_edgeFinset_le_relativeExtremalNumber`,
  `Papers.arxiv_2603_24515.of_relativeExtremalNumber_lt_card_edgeFinset`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_le_iff`,
  `Papers.arxiv_2603_24515.lt_relativeExtremalNumber_iff`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_le_iff_of_nonneg`,
  `Papers.arxiv_2603_24515.lt_relativeExtremalNumber_iff_of_nonneg`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_mono_left`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_mono_right`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_congr`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_top_eq_extremalNumber`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_le_card_edgeFinset`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_eq_card_edgeFinset_iff`.
* `Papers.arxiv_2603_24515.cycleGraph_isContained_subgraph_coe_iff`,
  `Papers.arxiv_2603_24515.free_cycleGraph_subgraph_coe_iff`,
  `Papers.arxiv_2603_24515.card_edgeFinset_spanningCoe_eq_ncard_edgeSet`.
* `Papers.arxiv_2603_24515.VerstraeteEvenCyclePairProp`,
  `Papers.arxiv_2603_24515.VerstraeteEvenCycleConjecture`,
  `Papers.arxiv_2603_24515.verstraeteEvenCyclePairProp_iff_fintype`,
  `Papers.arxiv_2603_24515.verstraeteEvenCyclePairProp_iff_relativeExtremalNumber`,
  `Papers.arxiv_2603_24515.verstraeteEvenCyclePairProp_iff_subgraph`.
* `Papers.arxiv_2603_24515.hypercubeFlip`,
  `Papers.arxiv_2603_24515.hypercubeAuxGraph`,
  `Papers.arxiv_2603_24515.free_cycleGraph_four_hypercubeAuxGraph`,
  `Papers.arxiv_2603_24515.sum_card_edgeFinset_hypercubeAuxGraph_eq_sum_choose_degree`,
  `Papers.arxiv_2603_24515.card_edgeFinset_le_chung_of_free_cycleGraph_eight`,
  `Papers.arxiv_2603_24515.relativeExtremalNumber_hypercubeGraph_cycleGraph_eight_le`,
  `Papers.arxiv_2603_24515.isBigO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight`,
  `Papers.arxiv_2603_24515.isLittleO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight`.

## Source correspondence

* `cycles.tex`:
  * `\label{conj: main}` (Verstraëte's even-cycle conjecture):
    `VerstraeteEvenCyclePairProp`, `VerstraeteEvenCycleConjecture`,
    `verstraeteEvenCyclePairProp_iff_fintype`,
    `verstraeteEvenCyclePairProp_iff_relativeExtremalNumber`,
    `verstraeteEvenCyclePairProp_iff_subgraph`.
  * Host extremal number $\mathrm{ex}(G, H)$ (Section 2 preamble):
    `relativeExtremalNumber` and its order/isomorphism/subgraph bridge lemmas.
  * `\label{thm: C10}` and Chung's quantitative $O(n^{-1/4} e(Q_n))$ bound:
    `hypercubeAuxGraph`, `free_cycleGraph_four_hypercubeAuxGraph`,
    `sum_card_edgeFinset_hypercubeAuxGraph_eq_sum_choose_degree`,
    `card_edgeFinset_le_chung_of_free_cycleGraph_eight`,
    `relativeExtremalNumber_hypercubeGraph_cycleGraph_eight_le`,
    `isBigO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight`,
    `isLittleO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function SimpleGraph
open scoped Topology

namespace Papers.arxiv_2603_24515

/-! ### 1. Relative Extremal Number $\mathrm{ex}(G, H)$ and Subgraph Cycle Bridges -/

section RelativeExtremalNumber

/-- The **relative (or host) extremal number** $\mathrm{ex}(G, H)$ of a finite simple graph `G`
with respect to a forbidden graph `H`, defined as the maximum number of edges in an `H`-free
spanning subgraph `F ≤ G` (and `0` if no such spanning subgraph exists, which happens only when
`H` is edgeless on at most `Fintype.card V` vertices). -/
noncomputable def relativeExtremalNumber {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) : ℕ := by
  classical
  exact (Finset.univ.filter fun F : SimpleGraph V ↦ F ≤ G ∧ H.Free F).sup (#·.edgeFinset)

/-- Definitional expansion of `relativeExtremalNumber` over classical `Finset` filtering. -/
theorem relativeExtremalNumber_def {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    relativeExtremalNumber G H = by
      classical
      exact (Finset.univ.filter fun F : SimpleGraph V ↦ F ≤ G ∧ H.Free F).sup (#·.edgeFinset) :=
  by rfl

/-- Every `H`-free spanning subgraph `F ≤ G` has at most `relativeExtremalNumber G H` edges. -/
theorem card_edgeFinset_le_relativeExtremalNumber {V W : Type*} [Fintype V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {H : SimpleGraph W}
    (hFG : F ≤ G) (hFree : H.Free F) :
    #F.edgeFinset ≤ relativeExtremalNumber G H := by
  classical
  unfold relativeExtremalNumber
  have hmem : F ∈ Finset.univ.filter (fun F' : SimpleGraph V ↦ F' ≤ G ∧ H.Free F') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFG, hFree⟩
  have hsup := Finset.le_sup (f := fun F' : SimpleGraph V ↦ #F'.edgeFinset) hmem
  convert hsup

/-- Any spanning subgraph `F ≤ G` with strictly more than `relativeExtremalNumber G H` edges
contains a copy of `H`. -/
theorem of_relativeExtremalNumber_lt_card_edgeFinset {V W : Type*} [Fintype V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {H : SimpleGraph W}
    (hFG : F ≤ G) (hlt : relativeExtremalNumber G H < #F.edgeFinset) :
    H ⊑ F := by
  by_contra hnot
  exact (hlt.not_ge (card_edgeFinset_le_relativeExtremalNumber hFG hnot)).elim

/-- Upper-bound characterization of `relativeExtremalNumber G H`. -/
theorem relativeExtremalNumber_le_iff {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    relativeExtremalNumber G H ≤ m ↔
      ∀ ⦃F : SimpleGraph V⦄ [DecidableRel F.Adj], F ≤ G → H.Free F → #F.edgeFinset ≤ m := by
  classical
  unfold relativeExtremalNumber
  rw [Finset.sup_le_iff]
  refine ⟨fun h F _ hFG hFree ↦ ?_, fun h F hmem ↦ ?_⟩
  · have hmem : F ∈ Finset.univ.filter (fun F' : SimpleGraph V ↦ F' ≤ G ∧ H.Free F') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFG, hFree⟩
    convert h F hmem
  · obtain ⟨-, hFG, hFree⟩ := Finset.mem_filter.mp hmem
    exact h hFG hFree

/-- Strict lower-bound characterization of `relativeExtremalNumber G H`. -/
theorem lt_relativeExtremalNumber_iff {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) (m : ℕ) :
    m < relativeExtremalNumber G H ↔
      ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
        F ≤ G ∧ H.Free F ∧ m < #F.edgeFinset := by
  classical
  unfold relativeExtremalNumber
  rw [Finset.lt_sup_iff]
  refine ⟨fun ⟨F, hmem, hlt⟩ ↦ ?_, fun ⟨F, _, hFG, hFree, hlt⟩ ↦ ?_⟩
  · obtain ⟨-, hFG, hFree⟩ := Finset.mem_filter.mp hmem
    exact ⟨F, inferInstance, hFG, hFree, hlt⟩
  · refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFG, hFree⟩, ?_⟩
    convert hlt

/-- Floor-semiring upper-bound characterization of `relativeExtremalNumber G H` for `0 ≤ m`. -/
theorem relativeExtremalNumber_le_iff_of_nonneg {V W R : Type*} [Fintype V]
    [Semiring R] [LinearOrder R] [FloorSemiring R]
    (G : SimpleGraph V) (H : SimpleGraph W) {m : R} (hm : 0 ≤ m) :
    (relativeExtremalNumber G H : R) ≤ m ↔
      ∀ ⦃F : SimpleGraph V⦄ [DecidableRel F.Adj], F ≤ G → H.Free F → (#F.edgeFinset : R) ≤ m := by
  simp_rw [← Nat.le_floor_iff hm]
  exact relativeExtremalNumber_le_iff G H ⌊m⌋₊

/-- Floor-semiring strict lower-bound characterization of `relativeExtremalNumber G H`
for `0 ≤ m`. -/
theorem lt_relativeExtremalNumber_iff_of_nonneg {V W R : Type*} [Fintype V]
    [Semiring R] [LinearOrder R] [FloorSemiring R]
    (G : SimpleGraph V) (H : SimpleGraph W) {m : R} (hm : 0 ≤ m) :
    m < (relativeExtremalNumber G H : R) ↔
      ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
        F ≤ G ∧ H.Free F ∧ m < (#F.edgeFinset : R) := by
  simp_rw [← Nat.floor_lt hm]
  exact lt_relativeExtremalNumber_iff G H ⌊m⌋₊

/-- Monotonicity of `relativeExtremalNumber` in the host graph: `G₁ ≤ G₂` implies
`relativeExtremalNumber G₁ H ≤ relativeExtremalNumber G₂ H`. -/
theorem relativeExtremalNumber_mono_left {V W : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W} (hG : G₁ ≤ G₂) :
    relativeExtremalNumber G₁ H ≤ relativeExtremalNumber G₂ H := by
  rw [relativeExtremalNumber_le_iff]
  intro F _ hFG₁ hFree
  exact card_edgeFinset_le_relativeExtremalNumber (hFG₁.trans hG) hFree

/-- Anti-monotonicity of `relativeExtremalNumber` in the forbidden graph under containment:
if `H₁ ⊑ H₂`, then `relativeExtremalNumber G H₁ ≤ relativeExtremalNumber G H₂`. -/
theorem relativeExtremalNumber_mono_right {V W₁ W₂ : Type*} [Fintype V]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hH : H₁ ⊑ H₂) :
    relativeExtremalNumber G H₁ ≤ relativeExtremalNumber G H₂ := by
  rw [relativeExtremalNumber_le_iff]
  intro F _ hFG hFree
  exact card_edgeFinset_le_relativeExtremalNumber hFG fun hcont ↦ hFree (hH.trans hcont)

private lemma relativeExtremalNumber_le_of_iso {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    relativeExtremalNumber G₁ H₁ ≤ relativeExtremalNumber G₂ H₂ := by
  classical
  rw [relativeExtremalNumber_le_iff]
  intro F _ hFG₁ hFree
  let F' : SimpleGraph V₂ := F.map eG.toEquiv.toEmbedding
  have hF'G₂ : F' ≤ G₂ := by
    intro x y hxy
    rcases hxy with ⟨_, u, v, huv, rfl, rfl⟩
    exact eG.map_rel_iff.mpr (hFG₁ huv)
  have hFree' : H₂.Free F' := (free_congr eH (Iso.map eG.toEquiv F)).mp hFree
  have hcard : #F.edgeFinset = #F'.edgeFinset := by
    rw [← F.card_edgeSet, ← F'.card_edgeSet]
    exact Fintype.card_congr (Iso.map eG.toEquiv F).mapEdgeSet
  rw [hcard]
  exact card_edgeFinset_le_relativeExtremalNumber hF'G₂ hFree'

/-- Isomorphism invariance of `relativeExtremalNumber` in both the host graph and the forbidden
graph. -/
theorem relativeExtremalNumber_congr {V₁ V₂ W₁ W₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    relativeExtremalNumber G₁ H₁ = relativeExtremalNumber G₂ H₂ :=
  le_antisymm
    (relativeExtremalNumber_le_of_iso eG eH)
    (relativeExtremalNumber_le_of_iso eG.symm eH.symm)

/-- On the complete host graph `⊤ : SimpleGraph (Fin n)`, `relativeExtremalNumber` agrees with
Mathlib's classical Turán extremal number `SimpleGraph.extremalNumber n H`. -/
@[simp]
theorem relativeExtremalNumber_top_eq_extremalNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    relativeExtremalNumber (⊤ : SimpleGraph (Fin n)) H = SimpleGraph.extremalNumber n H := by
  refine le_antisymm ?_ ?_
  · rw [relativeExtremalNumber_le_iff]
    intro F _ _ hFree
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hFree
  · have hle := (extremalNumber_le_iff (V := Fin n) H
      (relativeExtremalNumber (⊤ : SimpleGraph (Fin n)) H)).mpr
      fun F _ hFree ↦ card_edgeFinset_le_relativeExtremalNumber le_top hFree
    rwa [Fintype.card_fin] at hle

/-- Over any finite vertex type `V`, `relativeExtremalNumber (⊤ : SimpleGraph V) H` equals
`SimpleGraph.extremalNumber (Fintype.card V) H`. -/
theorem relativeExtremalNumber_top_eq_extremalNumber_card {V W : Type*} [Fintype V]
    (H : SimpleGraph W) :
    relativeExtremalNumber (⊤ : SimpleGraph V) H =
      SimpleGraph.extremalNumber (Fintype.card V) H := by
  have e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    Iso.completeGraph (Fintype.equivFin V)
  rw [relativeExtremalNumber_congr e Iso.refl, relativeExtremalNumber_top_eq_extremalNumber]

/-- `relativeExtremalNumber G H` never exceeds the total number of edges `#G.edgeFinset` of `G`. -/
theorem relativeExtremalNumber_le_card_edgeFinset {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) :
    relativeExtremalNumber G H ≤ #G.edgeFinset := by
  rw [relativeExtremalNumber_le_iff]
  intro F _ hFG _
  exact Finset.card_le_card (edgeFinset_mono hFG)

/-- For any non-empty forbidden graph `H ≠ ⊥`, there exists an `H`-free spanning subgraph `F ≤ G`
attaining `#F.edgeFinset = relativeExtremalNumber G H`. -/
theorem exists_spanning_eq_relativeExtremalNumber {V W : Type*} [Fintype V]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H ≠ ⊥) :
    ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
      F ≤ G ∧ H.Free F ∧ #F.edgeFinset = relativeExtremalNumber G H := by
  classical
  let S := Finset.univ.filter fun F : SimpleGraph V ↦ F ≤ G ∧ H.Free F
  have hbot : (⊥ : SimpleGraph V) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le,
    free_bot hH⟩
  obtain ⟨F, hFS, hsup⟩ := S.exists_mem_eq_sup ⟨⊥, hbot⟩ (fun F' : SimpleGraph V ↦ #F'.edgeFinset)
  obtain ⟨-, hFG, hFree⟩ := Finset.mem_filter.mp hFS
  refine ⟨F, inferInstance, hFG, hFree, ?_⟩
  unfold relativeExtremalNumber
  convert hsup.symm

/-- For a non-empty forbidden graph `H ≠ ⊥` (guarding against `⊥.Free ⊥ = False` when `G = ⊥`),
`relativeExtremalNumber G H = #G.edgeFinset` holds if and only if `G` itself is `H`-free. -/
theorem relativeExtremalNumber_eq_card_edgeFinset_iff {V W : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : SimpleGraph W} (hH : H ≠ ⊥) :
    relativeExtremalNumber G H = #G.edgeFinset ↔ H.Free G := by
  refine ⟨fun heq ↦ ?_, fun hFree ↦ le_antisymm
    (relativeExtremalNumber_le_card_edgeFinset G H)
    (card_edgeFinset_le_relativeExtremalNumber le_rfl hFree)⟩
  obtain ⟨F, _, hFG, hFree, hcard⟩ := exists_spanning_eq_relativeExtremalNumber G hH
  have hsub : F.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hFG
  have heq_edges : F.edgeFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hFG_eq : F = G := edgeFinset_inj.mp heq_edges
  rwa [← hFG_eq]

/-- Every vertex of `SimpleGraph.cycleGraph m` for `3 ≤ m` is incident to an edge, so any copy of
`cycleGraph m` in `S.spanningCoe` lands inside `S.verts`; consequently `cycleGraph m` is contained
in `S.coe` if and only if it is contained in `S.spanningCoe`. -/
theorem cycleGraph_isContained_subgraph_coe_iff {V : Type*} {G : SimpleGraph V}
    (S : G.Subgraph) {m : ℕ} (hm : 3 ≤ m) :
    SimpleGraph.cycleGraph m ⊑ S.coe ↔ SimpleGraph.cycleGraph m ⊑ S.spanningCoe := by
  refine ⟨fun h ↦ h.trans ⟨S.coeEmbeddingSpanningCoe.toCopy⟩, fun ⟨c⟩ ↦ ?_⟩
  have hverts : ∀ i : Fin m, c i ∈ S.verts := fun i ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hadj : (SimpleGraph.cycleGraph (k + 3)).Adj i (i + 1) := by
      rw [SimpleGraph.cycleGraph_adj]
      right
      simp
    exact S.edge_vert (c.toHom.map_adj hadj)
  refine ⟨⟨{ toFun := fun i ↦ ⟨c i, hverts i⟩
             map_rel' := fun hadj ↦ c.toHom.map_adj hadj },
    fun i j hij ↦ c.injective (congrArg Subtype.val hij)⟩⟩

/-- For `3 ≤ m` and any subgraph `S : G.Subgraph`, `S.coe` is `C_m`-free if and only if the
spanning subgraph `S.spanningCoe` is `C_m`-free. -/
theorem free_cycleGraph_subgraph_coe_iff {V : Type*} {G : SimpleGraph V}
    (S : G.Subgraph) {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.cycleGraph m).Free S.coe ↔ (SimpleGraph.cycleGraph m).Free S.spanningCoe :=
  (cycleGraph_isContained_subgraph_coe_iff S hm).not

/-- The edge count `#S.spanningCoe.edgeFinset` of a subgraph's spanning coercion equals
`S.edgeSet.ncard`. -/
theorem card_edgeFinset_spanningCoe_eq_ncard_edgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} (S : G.Subgraph) [DecidableRel S.spanningCoe.Adj] :
    #S.spanningCoe.edgeFinset = S.edgeSet.ncard := by
  rw [← Subgraph.edgeSet_spanningCoe S, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

end RelativeExtremalNumber

/-! ### 2. Verstraëte's Even-Cycle Conjecture -/

section VerstraeteConjecture

/-- **Verstraëte's even-cycle property** for a pair `(ℓ, k)`: there exists a constant `c > 0`
such that every finite `C_{2k}`-free bipartite graph `G` has a `C_{2ℓ}`-free spanning subgraph `F`
retaining at least `c * #G.edgeFinset` edges. -/
def VerstraeteEvenCyclePairProp (ℓ k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      G.IsBipartite → (SimpleGraph.cycleGraph (2 * k)).Free G →
        ∃ (F : SimpleGraph (Fin N)) (_ : DecidableRel F.Adj),
          F ≤ G ∧ (SimpleGraph.cycleGraph (2 * ℓ)).Free F ∧
            c * (#G.edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ)

/-- Definitional expansion of `VerstraeteEvenCyclePairProp`. -/
theorem VerstraeteEvenCyclePairProp_def (ℓ k : ℕ) :
    VerstraeteEvenCyclePairProp ℓ k =
      (∃ c : ℝ, 0 < c ∧
        ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
          G.IsBipartite → (SimpleGraph.cycleGraph (2 * k)).Free G →
            ∃ (F : SimpleGraph (Fin N)) (_ : DecidableRel F.Adj),
              F ≤ G ∧ (SimpleGraph.cycleGraph (2 * ℓ)).Free F ∧
                c * (#G.edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ)) :=
  by rfl

/-- **Verstraëte's even-cycle conjecture** (as formulated by Kühn and Osthus, 2005): for all
integers `2 ≤ ℓ < k`, `VerstraeteEvenCyclePairProp ℓ k` holds. -/
def VerstraeteEvenCycleConjecture : Prop :=
  ∀ ℓ k : ℕ, 2 ≤ ℓ → ℓ < k → VerstraeteEvenCyclePairProp ℓ k

/-- Definitional expansion of `VerstraeteEvenCycleConjecture`. -/
theorem VerstraeteEvenCycleConjecture_def :
    VerstraeteEvenCycleConjecture =
      (∀ ℓ k : ℕ, 2 ≤ ℓ → ℓ < k → VerstraeteEvenCyclePairProp ℓ k) :=
  by rfl

private lemma isBipartite_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.IsBipartite ↔ G₂.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

private lemma card_edgeFinset_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    #G₁.edgeFinset = #G₂.edgeFinset := by
  rw [← G₁.card_edgeSet, ← G₂.card_edgeSet]
  exact Fintype.card_congr e.mapEdgeSet

/-- Universe-polymorphic equivalence showing `VerstraeteEvenCyclePairProp ℓ k` is equivalent to
quantifying over all finite vertex types `V : Type u`. -/
theorem verstraeteEvenCyclePairProp_iff_fintype.{u} (ℓ k : ℕ) :
    VerstraeteEvenCyclePairProp ℓ k ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsBipartite → (SimpleGraph.cycleGraph (2 * k)).Free G →
            ∃ (F : SimpleGraph V) (_ : DecidableRel F.Adj),
              F ≤ G ∧ (SimpleGraph.cycleGraph (2 * ℓ)).Free F ∧
                c * (#G.edgeFinset : ℝ) ≤ (#F.edgeFinset : ℝ) := by
  refine ⟨fun ⟨c, hc, hN⟩ ↦ ⟨c, hc, fun V _ G _ hBip hFree ↦ ?_⟩,
    fun ⟨c, hc, hV⟩ ↦ ⟨c, hc, fun N G _ hBip hFree ↦ ?_⟩⟩
  · classical
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
    let eG : G ≃g G' := Iso.map eV G
    have hBip' : G'.IsBipartite := (isBipartite_congr eG).mp hBip
    have hFree' : (SimpleGraph.cycleGraph (2 * k)).Free G' :=
      (free_congr Iso.refl eG).mp hFree
    obtain ⟨F', _, hF'G', hFreeF', hcard'⟩ := hN (Fintype.card V) G' hBip' hFree'
    let F : SimpleGraph V := F'.map eV.symm.toEmbedding
    let eF : F' ≃g F := Iso.map eV.symm F'
    have hFG : F ≤ G := by
      intro u v huv
      rcases huv with ⟨_, x, y, hxy, rfl, rfl⟩
      rcases hF'G' hxy with ⟨_, u', v', hu'v', hx, hy⟩
      have hu : eV.symm.toEmbedding x = u' := eV.injective (by simp [← hx])
      have hv : eV.symm.toEmbedding y = v' := eV.injective (by simp [← hy])
      rwa [hu, hv]
    have hFreeF : (SimpleGraph.cycleGraph (2 * ℓ)).Free F :=
      (free_congr Iso.refl eF).mp hFreeF'
    have hcardG : #G.edgeFinset = #G'.edgeFinset := card_edgeFinset_eq_of_iso eG
    have hcardF : #F'.edgeFinset = #F.edgeFinset := card_edgeFinset_eq_of_iso eF
    refine ⟨F, inferInstance, hFG, hFreeF, ?_⟩
    rwa [hcardG, ← hcardF]
  · classical
    let eN : ULift.{u} (Fin N) ≃ Fin N := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin N)) := G.map eN.symm.toEmbedding
    let eG : G ≃g G' := Iso.map eN.symm G
    have hBip' : G'.IsBipartite := (isBipartite_congr eG).mp hBip
    have hFree' : (SimpleGraph.cycleGraph (2 * k)).Free G' :=
      (free_congr Iso.refl eG).mp hFree
    obtain ⟨F', _, hF'G', hFreeF', hcard'⟩ := hV (ULift.{u} (Fin N)) G' hBip' hFree'
    let F : SimpleGraph (Fin N) := F'.map eN.toEmbedding
    let eF : F' ≃g F := Iso.map eN F'
    have hFG : F ≤ G := by
      intro u v huv
      rcases huv with ⟨_, x, y, hxy, rfl, rfl⟩
      rcases hF'G' hxy with ⟨_, u', v', hu'v', hx, hy⟩
      have hu : eN.toEmbedding x = u' := eN.symm.injective (by simp [← hx])
      have hv : eN.toEmbedding y = v' := eN.symm.injective (by simp [← hy])
      rwa [hu, hv]
    have hFreeF : (SimpleGraph.cycleGraph (2 * ℓ)).Free F :=
      (free_congr Iso.refl eF).mp hFreeF'
    have hcardG : #G.edgeFinset = #G'.edgeFinset := card_edgeFinset_eq_of_iso eG
    have hcardF : #F'.edgeFinset = #F.edgeFinset := card_edgeFinset_eq_of_iso eF
    refine ⟨F, inferInstance, hFG, hFreeF, ?_⟩
    rwa [hcardG, ← hcardF]

/-- For `1 ≤ ℓ`, `VerstraeteEvenCyclePairProp ℓ k` is equivalent to the relative-extremal-number
lower bound `c * #G.edgeFinset ≤ relativeExtremalNumber G (cycleGraph (2 * ℓ))` across all finite
`C_{2k}`-free bipartite graphs `G`. -/
theorem verstraeteEvenCyclePairProp_iff_relativeExtremalNumber.{u} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : ℕ) :
    VerstraeteEvenCyclePairProp ℓ k ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsBipartite → (SimpleGraph.cycleGraph (2 * k)).Free G →
            c * (#G.edgeFinset : ℝ) ≤
              (relativeExtremalNumber G (SimpleGraph.cycleGraph (2 * ℓ)) : ℝ) := by
  rw [verstraeteEvenCyclePairProp_iff_fintype.{u}]
  have hne_bot : SimpleGraph.cycleGraph (2 * ℓ) ≠ ⊥ := by
    obtain ⟨m, hm⟩ : ∃ m, 2 * ℓ = m + 2 := ⟨2 * ℓ - 2, by omega⟩
    rw [hm]
    intro hbot
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj 0 1 := by
      rw [SimpleGraph.cycleGraph_adj]
      right
      simp
    rw [hbot] at hadj
    exact hadj
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun V _ G _ hBip hFree ↦ ?_⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun V _ G _ hBip hFree ↦ ?_⟩⟩
  · obtain ⟨F, _, hFG, hFreeF, hcard⟩ := h V G hBip hFree
    exact hcard.trans (Nat.cast_le.mpr (card_edgeFinset_le_relativeExtremalNumber hFG hFreeF))
  · obtain ⟨F, _, hFG, hFreeF, hcard⟩ := exists_spanning_eq_relativeExtremalNumber G hne_bot
    refine ⟨F, inferInstance, hFG, hFreeF, ?_⟩
    rw [hcard]
    exact h V G hBip hFree

/-- For `2 ≤ ℓ`, `VerstraeteEvenCyclePairProp ℓ k` is equivalent to the `G.Subgraph` formulation
(matching the standard graph-theoretic notion of not-necessarily-spanning subgraphs). -/
theorem verstraeteEvenCyclePairProp_iff_subgraph.{u} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) :
    VerstraeteEvenCyclePairProp ℓ k ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsBipartite → (SimpleGraph.cycleGraph (2 * k)).Free G →
            ∃ S : G.Subgraph,
              (SimpleGraph.cycleGraph (2 * ℓ)).Free S.coe ∧
                c * (#G.edgeFinset : ℝ) ≤ (S.edgeSet.ncard : ℝ) := by
  rw [verstraeteEvenCyclePairProp_iff_fintype.{u}]
  have hm : 3 ≤ 2 * ℓ := by omega
  refine ⟨fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun V _ G _ hBip hFree ↦ ?_⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨c, hc, fun V _ G _ hBip hFree ↦ ?_⟩⟩
  · obtain ⟨F, _, hFG, hFreeF, hcard⟩ := h V G hBip hFree
    let S : G.Subgraph := SimpleGraph.toSubgraph F hFG
    have hspan : S.spanningCoe = F := by
      ext u v
      rfl
    have hFreeS : (SimpleGraph.cycleGraph (2 * ℓ)).Free S.coe := by
      rw [free_cycleGraph_subgraph_coe_iff S hm, hspan]
      exact hFreeF
    have hcardS : #F.edgeFinset = S.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset F.edgeFinset, SimpleGraph.coe_edgeFinset, ← hspan,
        Subgraph.edgeSet_spanningCoe]
    refine ⟨S, hFreeS, ?_⟩
    rwa [← hcardS]
  · classical
    obtain ⟨S, hFreeS, hcardS⟩ := h V G hBip hFree
    refine ⟨S.spanningCoe, inferInstance, S.spanningCoe_le,
      (free_cycleGraph_subgraph_coe_iff S hm).mp hFreeS, ?_⟩
    rwa [card_edgeFinset_spanningCoe_eq_ncard_edgeSet]

end VerstraeteConjecture

/-! ### 3. Chung's $C_8$-Free Hypercube Theorem -/

section ChungHypercube

/-- Coordinate bit-flip `Function.update x i (!x i)` on a vertex `x : Fin n → Bool` of the
$n$-dimensional hypercube. -/
def hypercubeFlip {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- Definitional expansion of `hypercubeFlip`. -/
@[simp, grind =]
theorem hypercubeFlip_apply {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    hypercubeFlip x i j = Function.update x i (!x i) j :=
  by rfl

private lemma hypercubeFlip_self {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    hypercubeFlip (hypercubeFlip x i) i = x := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [hypercubeFlip]
  · simp [hypercubeFlip, hji]

private lemma hypercubeFlip_comm {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    hypercubeFlip (hypercubeFlip x i) j = hypercubeFlip (hypercubeFlip x j) i := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [hypercubeFlip, hij, hij.symm]
  · by_cases hkj : k = j
    · subst hkj
      simp [hypercubeFlip, hij, hij.symm]
    · simp [hypercubeFlip, hki, hkj]

private lemma hypercubeFlip_injective_right {n : ℕ} (x : Fin n → Bool) :
    Function.Injective (hypercubeFlip x) := by
  intro i j hij
  by_contra hne
  have hval := congrFun hij i
  simp only [hypercubeFlip_apply, Function.update_self, Function.update_of_ne hne] at hval
  exact Bool.not_ne_self (x i) hval

private lemma hypercubeFlip_injective_left {n : ℕ} (i : Fin n) :
    Function.Injective (fun x : Fin n → Bool ↦ hypercubeFlip x i) :=
  Function.LeftInverse.injective (g := fun x ↦ hypercubeFlip x i) (fun x ↦ hypercubeFlip_self x i)

private lemma diffFinset_hypercubeFlip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ hypercubeFlip x i k ≠ x k) = {i} := by
  ext k
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, hypercubeFlip_apply]
  by_cases hki : k = i
  · subst hki
    simp
  · simp [hki]

private lemma diffFinset_hypercubeFlip_two {n : ℕ} (x : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun k : Fin n ↦ hypercubeFlip (hypercubeFlip x i) j k ≠ x k) = {i, j} := by
  ext k
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, hypercubeFlip_apply]
  by_cases hki : k = i
  · subst hki
    simp [Function.update_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [Function.update_of_ne hij.symm]
    · simp [hki, hkj]

/-- **Chung's coordinate auxiliary graph** at `x : Fin n → Bool` for a subgraph `G` of the
hypercube: two distinct coordinates `i, j : Fin n` are adjacent if and only if for
`y = hypercubeFlip (hypercubeFlip x i) j`, both `{y, hypercubeFlip y i}` and
`{y, hypercubeFlip y j}` are edges of `G`. -/
def hypercubeAuxGraph {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (x : Fin n → Bool) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧
    G.Adj (hypercubeFlip (hypercubeFlip x i) j)
      (hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) i) ∧
    G.Adj (hypercubeFlip (hypercubeFlip x i) j)
      (hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) j)
  symm := ⟨fun i j ⟨hij, hi, hj⟩ ↦ by
    refine ⟨hij.symm, ?_, ?_⟩
    · rwa [hypercubeFlip_comm x hij.symm]
    · rwa [hypercubeFlip_comm x hij.symm]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `hypercubeAuxGraph`'s adjacency relation. -/
theorem hypercubeAuxGraph_adj_def {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (x : Fin n → Bool)
    (i j : Fin n) :
    (hypercubeAuxGraph G x).Adj i j =
      (i ≠ j ∧
        G.Adj (hypercubeFlip (hypercubeFlip x i) j)
          (hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) i) ∧
        G.Adj (hypercubeFlip (hypercubeFlip x i) j)
          (hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) j)) :=
  by rfl

/-- Adjacency in `hypercubeAuxGraph G x` in simplified form: `i` and `j` are adjacent iff `i ≠ j`
and `y = hypercubeFlip (hypercubeFlip x i) j` is adjacent in `G` to both `hypercubeFlip x j` and
`hypercubeFlip x i`. -/
@[simp, grind =]
theorem hypercubeAuxGraph_adj {n : ℕ} {G : SimpleGraph (Fin n → Bool)} {x : Fin n → Bool}
    {i j : Fin n} :
    (hypercubeAuxGraph G x).Adj i j ↔
      i ≠ j ∧
        G.Adj (hypercubeFlip (hypercubeFlip x i) j) (hypercubeFlip x j) ∧
        G.Adj (hypercubeFlip (hypercubeFlip x i) j) (hypercubeFlip x i) := by
  change (i ≠ j ∧ _ ∧ _) ↔ _
  refine and_congr_right fun hij ↦ ?_
  have h1 : hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) i = hypercubeFlip x j := by
    rw [hypercubeFlip_comm x hij, hypercubeFlip_self]
  have h2 : hypercubeFlip (hypercubeFlip (hypercubeFlip x i) j) j = hypercubeFlip x i :=
    hypercubeFlip_self (hypercubeFlip x i) j
  rw [h1, h2]

instance instDecidableRelHypercubeAuxGraphAdj {n : ℕ} (G : SimpleGraph (Fin n → Bool))
    [DecidableRel G.Adj] (x : Fin n → Bool) :
    DecidableRel (hypercubeAuxGraph G x).Adj := fun i j ↦
  decidable_of_iff
    (i ≠ j ∧
      G.Adj (hypercubeFlip (hypercubeFlip x i) j) (hypercubeFlip x j) ∧
      G.Adj (hypercubeFlip (hypercubeFlip x i) j) (hypercubeFlip x i))
    hypercubeAuxGraph_adj.symm

/-- **Chung's auxiliary $C_4$-freeness lemma**: if `G` is a $C_8$-free subgraph of the hypercube,
then `hypercubeAuxGraph G x` is $C_4$-free for every vertex `x : Fin n → Bool`, because any
$4$-cycle `(i₀, i₁, i₂, i₃)` in `hypercubeAuxGraph G x` lifts to an $8$-cycle in `G` alternating
between Hamming spheres of radii $1$ and $2$ around `x`. -/
theorem free_cycleGraph_four_hypercubeAuxGraph {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hFree : (SimpleGraph.cycleGraph 8).Free G) (x : Fin n → Bool) :
    (SimpleGraph.cycleGraph 4).Free (hypercubeAuxGraph G x) := by
  rintro ⟨c⟩
  let i0 : Fin n := c 0
  let i1 : Fin n := c 1
  let i2 : Fin n := c 2
  let i3 : Fin n := c 3
  have hadj01 : (hypercubeAuxGraph G x).Adj i0 i1 :=
    c.toHom.map_adj (show (SimpleGraph.cycleGraph 4).Adj 0 1 by decide)
  have hadj12 : (hypercubeAuxGraph G x).Adj i1 i2 :=
    c.toHom.map_adj (show (SimpleGraph.cycleGraph 4).Adj 1 2 by decide)
  have hadj23 : (hypercubeAuxGraph G x).Adj i2 i3 :=
    c.toHom.map_adj (show (SimpleGraph.cycleGraph 4).Adj 2 3 by decide)
  have hadj30 : (hypercubeAuxGraph G x).Adj i3 i0 :=
    c.toHom.map_adj (show (SimpleGraph.cycleGraph 4).Adj 3 0 by decide)
  rw [hypercubeAuxGraph_adj] at hadj01 hadj12 hadj23 hadj30
  let f : Fin 8 → (Fin n → Bool)
    | 0 => hypercubeFlip x i0
    | 1 => hypercubeFlip (hypercubeFlip x i0) i1
    | 2 => hypercubeFlip x i1
    | 3 => hypercubeFlip (hypercubeFlip x i1) i2
    | 4 => hypercubeFlip x i2
    | 5 => hypercubeFlip (hypercubeFlip x i2) i3
    | 6 => hypercubeFlip x i3
    | 7 => hypercubeFlip (hypercubeFlip x i3) i0
  have hstep : ∀ a : Fin 8, G.Adj (f a) (f (a + 1)) := by
    intro a
    fin_cases a
    · exact hadj01.2.2.symm
    · exact hadj01.2.1
    · exact hadj12.2.2.symm
    · exact hadj12.2.1
    · exact hadj23.2.2.symm
    · exact hadj23.2.1
    · exact hadj30.2.2.symm
    · exact hadj30.2.1
  have hmap : ∀ {a b : Fin 8}, (SimpleGraph.cycleGraph 8).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    rw [SimpleGraph.cycleGraph_adj] at hab
    rcases hab with h1 | h2
    · have ha : a = b + 1 := by
        have := congrArg (· + b) h1
        simpa [sub_add_cancel, add_comm] using this
      subst ha
      exact (hstep b).symm
    · have hb : b = a + 1 := by
        have := congrArg (· + a) h2
        simpa [sub_add_cancel, add_comm] using this
      subst hb
      exact hstep a
  -- Distinctness of the 8 vertices via the support `{k | v k ≠ x k}` of size 1 vs size 2:
  let supp : (Fin n → Bool) → Finset (Fin n) := fun v ↦ Finset.univ.filter fun k ↦ v k ≠ x k
  have hsupp0 : supp (f 0) = {c 0} := diffFinset_hypercubeFlip x (c 0)
  have hsupp2 : supp (f 2) = {c 1} := diffFinset_hypercubeFlip x (c 1)
  have hsupp4 : supp (f 4) = {c 2} := diffFinset_hypercubeFlip x (c 2)
  have hsupp6 : supp (f 6) = {c 3} := diffFinset_hypercubeFlip x (c 3)
  have hsupp1 : supp (f 1) = {c 0, c 1} := diffFinset_hypercubeFlip_two x hadj01.1
  have hsupp3 : supp (f 3) = {c 1, c 2} := diffFinset_hypercubeFlip_two x hadj12.1
  have hsupp5 : supp (f 5) = {c 2, c 3} := diffFinset_hypercubeFlip_two x hadj23.1
  have hsupp7 : supp (f 7) = {c 3, c 0} := diffFinset_hypercubeFlip_two x hadj30.1
  have hcard1 : ∀ r : Fin 4, #(supp (f ⟨2 * r.val, by omega⟩)) = 1 := by
    intro r
    fin_cases r <;> simp [hsupp0, hsupp2, hsupp4, hsupp6]
  have hcard2 : ∀ r : Fin 4, #(supp (f ⟨2 * r.val + 1, by omega⟩)) = 2 := by
    intro r
    fin_cases r
    · rw [hsupp1]; exact Finset.card_pair hadj01.1
    · rw [hsupp3]; exact Finset.card_pair hadj12.1
    · rw [hsupp5]; exact Finset.card_pair hadj23.1
    · rw [hsupp7]; exact Finset.card_pair hadj30.1
  have hsing_ne : ∀ {p q : Fin 4}, ({c p} : Finset (Fin n)) = {c q} → p = q :=
    fun h ↦ c.injective (Finset.singleton_inj.mp h)
  have hpair_ne : ∀ {p q r s : Fin 4},
      ({c p, c q} : Finset (Fin n)) = {c r, c s} → p = r ∧ q = s ∨ p = s ∧ q = r := by
    intro p q r s heq
    have hp : c p ∈ ({c r, c s} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
    have hq : c q ∈ ({c r, c s} : Finset (Fin n)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    replace hp : p = r ∨ p = s := hp.imp (fun h ↦ c.injective h) (fun h ↦ c.injective h)
    replace hq : q = r ∨ q = s := hq.imp (fun h ↦ c.injective h) (fun h ↦ c.injective h)
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · have hs : c s ∈ ({c q, c q} : Finset (Fin n)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hs
      exact Or.inl ⟨rfl, (c.injective hs).symm⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · have hr : c r ∈ ({c q, c q} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hr
      exact Or.inl ⟨(c.injective hr).symm, rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hs : supp (f a) = supp (f b) := congrArg supp hab
    have h12_ne : ∀ r s : Fin 4,
        supp (f ⟨2 * r.val, by omega⟩) ≠ supp (f ⟨2 * s.val + 1, by omega⟩) := by
      intro r s h
      have hc1 := hcard1 r
      have hc2 := hcard2 s
      rw [h] at hc1
      exact absurd (hc1.symm.trans hc2) (by decide)
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h12_ne 0 0 hs).elim
    · exact False.elim (by rw [hsupp0, hsupp2] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 0 1 hs).elim
    · exact False.elim (by rw [hsupp0, hsupp4] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 0 2 hs).elim
    · exact False.elim (by rw [hsupp0, hsupp6] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 0 3 hs).elim
    · exact (h12_ne 0 0 hs.symm).elim
    · rfl
    · exact (h12_ne 1 0 hs.symm).elim
    · exact False.elim (by rw [hsupp1, hsupp3] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 2 0 hs.symm).elim
    · exact False.elim (by rw [hsupp1, hsupp5] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 3 0 hs.symm).elim
    · exact False.elim (by rw [hsupp1, hsupp7] at hs; have := hpair_ne hs; revert this; decide)
    · exact False.elim (by rw [hsupp2, hsupp0] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 1 0 hs).elim
    · rfl
    · exact (h12_ne 1 1 hs).elim
    · exact False.elim (by rw [hsupp2, hsupp4] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 1 2 hs).elim
    · exact False.elim (by rw [hsupp2, hsupp6] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 1 3 hs).elim
    · exact (h12_ne 0 1 hs.symm).elim
    · exact False.elim (by rw [hsupp3, hsupp1] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 1 1 hs.symm).elim
    · rfl
    · exact (h12_ne 2 1 hs.symm).elim
    · exact False.elim (by rw [hsupp3, hsupp5] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 3 1 hs.symm).elim
    · exact False.elim (by rw [hsupp3, hsupp7] at hs; have := hpair_ne hs; revert this; decide)
    · exact False.elim (by rw [hsupp4, hsupp0] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 2 0 hs).elim
    · exact False.elim (by rw [hsupp4, hsupp2] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 2 1 hs).elim
    · rfl
    · exact (h12_ne 2 2 hs).elim
    · exact False.elim (by rw [hsupp4, hsupp6] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 2 3 hs).elim
    · exact (h12_ne 0 2 hs.symm).elim
    · exact False.elim (by rw [hsupp5, hsupp1] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 1 2 hs.symm).elim
    · exact False.elim (by rw [hsupp5, hsupp3] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 2 2 hs.symm).elim
    · rfl
    · exact (h12_ne 3 2 hs.symm).elim
    · exact False.elim (by rw [hsupp5, hsupp7] at hs; have := hpair_ne hs; revert this; decide)
    · exact False.elim (by rw [hsupp6, hsupp0] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 3 0 hs).elim
    · exact False.elim (by rw [hsupp6, hsupp2] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 3 1 hs).elim
    · exact False.elim (by rw [hsupp6, hsupp4] at hs; exact absurd (hsing_ne hs) (by decide))
    · exact (h12_ne 3 2 hs).elim
    · rfl
    · exact (h12_ne 3 3 hs).elim
    · exact (h12_ne 0 3 hs.symm).elim
    · exact False.elim (by rw [hsupp7, hsupp1] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 1 3 hs.symm).elim
    · exact False.elim (by rw [hsupp7, hsupp3] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 2 3 hs.symm).elim
    · exact False.elim (by rw [hsupp7, hsupp5] at hs; have := hpair_ne hs; revert this; decide)
    · exact (h12_ne 3 3 hs.symm).elim
    · rfl
  exact hFree ⟨⟨{ toFun := f, map_rel' := hmap }, hinj⟩⟩

private lemma two_mul_choose_two (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]

private lemma twice_card_edgeFinset_eq_card_ordered_adj {U : Type*} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] :
    2 * #H.edgeFinset =
      #((Finset.univ : Finset (U × U)).filter fun p ↦ H.Adj p.1 p.2) := by
  rw [← H.sum_degrees_eq_twice_card_edges, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.card_filter, ← H.card_neighborFinset_eq_degree u]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

/-- **Double-counting identity for Chung's auxiliary graphs**: for any subgraph `G` of the
$n$-dimensional hypercube, summing `#(hypercubeAuxGraph G x).edgeFinset` over all vertices `x`
counts every cherry (unordered pair of incident edges of `G`) exactly once:
$$\sum_{x \in \{0, 1\}^n} |E(\mathrm{hypercubeAuxGraph}\;G\;x)|
  = \sum_{y \in \{0, 1\}^n} \binom{\deg_G(y)}{2}.$$ -/
theorem sum_card_edgeFinset_hypercubeAuxGraph_eq_sum_choose_degree {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} [DecidableRel G.Adj]
    (hG : G ≤ SimpleGraph.hypercubeGraph n) :
    ∑ x : Fin n → Bool, #(hypercubeAuxGraph G x).edgeFinset =
      ∑ y : Fin n → Bool, (G.degree y).choose 2 := by
  suffices h2 : 2 * ∑ x : Fin n → Bool, #(hypercubeAuxGraph G x).edgeFinset =
      2 * ∑ y : Fin n → Bool, (G.degree y).choose 2 by omega
  have hlhs : 2 * ∑ x : Fin n → Bool, #(hypercubeAuxGraph G x).edgeFinset =
      ∑ p : Fin n × Fin n, ∑ y : Fin n → Bool,
        if p.1 ≠ p.2 ∧ G.Adj y (hypercubeFlip y p.1) ∧ G.Adj y (hypercubeFlip y p.2)
        then 1 else 0 := by
    rw [Finset.mul_sum]
    calc ∑ x : Fin n → Bool, 2 * #(hypercubeAuxGraph G x).edgeFinset
        = ∑ x : Fin n → Bool,
            #((Finset.univ : Finset (Fin n × Fin n)).filter
              fun p ↦ (hypercubeAuxGraph G x).Adj p.1 p.2) :=
          Finset.sum_congr rfl fun x _ ↦
            twice_card_edgeFinset_eq_card_ordered_adj (hypercubeAuxGraph G x)
      _ = ∑ x : Fin n → Bool, ∑ p : Fin n × Fin n,
            if (hypercubeAuxGraph G x).Adj p.1 p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ p : Fin n × Fin n, ∑ x : Fin n → Bool,
            if (hypercubeAuxGraph G x).Adj p.1 p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ p : Fin n × Fin n, ∑ y : Fin n → Bool,
            if p.1 ≠ p.2 ∧ G.Adj y (hypercubeFlip y p.1) ∧ G.Adj y (hypercubeFlip y p.2)
            then 1 else 0 := by
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
          let eij : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun x ↦ hypercubeFlip (hypercubeFlip x i) j
              invFun := fun y ↦ hypercubeFlip (hypercubeFlip y j) i
              left_inv := fun x ↦ by simp only [hypercubeFlip_self]
              right_inv := fun y ↦ by simp only [hypercubeFlip_self] }
          refine Fintype.sum_equiv eij _ _ fun x ↦ ?_
          have hadj_iff : (hypercubeAuxGraph G x).Adj i j ↔
              i ≠ j ∧ G.Adj (eij x) (hypercubeFlip (eij x) i) ∧
                G.Adj (eij x) (hypercubeFlip (eij x) j) := Iff.rfl
          simp only [hadj_iff]
  have hrhs : 2 * ∑ y : Fin n → Bool, (G.degree y).choose 2 =
      ∑ y : Fin n → Bool, ∑ p : Fin n × Fin n,
        if p.1 ≠ p.2 ∧ G.Adj y (hypercubeFlip y p.1) ∧ G.Adj y (hypercubeFlip y p.2)
        then 1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_filter, two_mul_choose_two]
    let D : Finset (Fin n) := Finset.univ.filter fun i ↦ G.Adj y (hypercubeFlip y i)
    have hdeg : G.degree y = #D := by
      rw [← G.card_neighborFinset_eq_degree y]
      have hmap :
          G.neighborFinset y = D.map ⟨hypercubeFlip y, hypercubeFlip_injective_right y⟩ := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, D]
        refine ⟨fun hyz ↦ ?_, fun ⟨i, hi, hzi⟩ ↦ hzi ▸ hi⟩
        obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp (hG hyz)
        exact ⟨i, hyz, rfl⟩
      rw [hmap, Finset.card_map]
    have hprod : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦
        p.1 ≠ p.2 ∧ G.Adj y (hypercubeFlip y p.1) ∧ G.Adj y (hypercubeFlip y p.2)) =
        D.offDiag := by
      ext ⟨i, j⟩
      simp [Finset.mem_offDiag, D, and_left_comm, and_comm]
    rw [hdeg, hprod, Finset.offDiag_card, Nat.mul_sub, mul_one]
  rw [hlhs, hrhs, Finset.sum_comm]

private lemma reiman_aux_le_rpow {n : ℕ} (hn : 1 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (hFree : (SimpleGraph.cycleGraph 4).Free H) :
    (#H.edgeFinset : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hcard : 1 ≤ Fintype.card (Fin n) := by simpa using hn
  have hreiman := SimpleGraph.card_edgeFinset_le_reiman_of_free_cycleGraph_four hcard hFree
  rw [Fintype.card_fin] at hreiman
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    nlinarith
  have hsqrt : Real.sqrt (4 * (n : ℝ) - 3) ≤ 2 * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (4 * (n : ℝ) - 3)
        ≤ Real.sqrt (4 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hrpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add hn_pos, Real.rpow_one]
  have h1 : (n : ℝ) / 4 * (1 + Real.sqrt (4 * (n : ℝ) - 3)) ≤
      (n : ℝ) / 4 * (3 * Real.sqrt (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

private lemma two_pow_mul_rpow_eq_edgeFinset_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((3 : ℝ) / 4) =
      (n : ℝ) ^ (-(1 : ℝ) / 4) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [SimpleGraph.card_edgeFinset_hypercubeGraph]
  push_cast
  have hrpow : (n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 := (Real.rpow_add hn_pos (-(1 : ℝ) / 4) 1).symm
    rw [Real.rpow_one] at h1
    exact h1.trans (by norm_num)
  calc (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((3 : ℝ) / 4)
      = ((n : ℝ) ^ (-(1 : ℝ) / 4) * (n : ℝ)) * (2 : ℝ) ^ (n - 1) := by rw [hrpow, mul_comm]
    _ = (n : ℝ) ^ (-(1 : ℝ) / 4) * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) := by ring

/-- **Chung's quantitative $C_8$-free hypercube theorem** (Chung, 1992): for `1 ≤ n`, every
$C_8$-free subgraph `G ≤ SimpleGraph.hypercubeGraph n` satisfies
$$|E(G)| \le \frac{5}{2} n^{-1/4} |E(Q_n)|.$$ -/
theorem card_edgeFinset_le_chung_of_free_cycleGraph_eight {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n → Bool)} [DecidableRel G.Adj]
    (hG : G ≤ SimpleGraph.hypercubeGraph n)
    (hFree : (SimpleGraph.cycleGraph 8).Free G) :
    (#G.edgeFinset : ℝ) ≤
      (5 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) *
        (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
  set m : ℝ := (#G.edgeFinset : ℝ)
  set V : Finset (Fin n → Bool) := Finset.univ
  have hV_card : (V.card : ℝ) = (2 : ℝ) ^ n := by
    simp [V, Fintype.card_pi]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_deg : ∑ y ∈ V, (G.degree y : ℝ) = 2 * m := by
    have h := congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    push_cast at h
    exact h
  -- Cauchy-Schwarz: `(2m)^2 = (∑ deg y)^2 ≤ 2^n * ∑ (deg y)^2`
  have hcs : (2 * m) ^ 2 ≤ (2 : ℝ) ^ n * ∑ y ∈ V, (G.degree y : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := V) (f := fun y ↦ (G.degree y : ℝ))
    rwa [hsum_deg, hV_card] at h
  -- Relate `∑ (deg y)^2 - 2m` to `2 * ∑ (deg y).choose 2`
  have hchoose_real : ∀ d : ℕ, (d : ℝ) ^ 2 - (d : ℝ) = 2 * ((d.choose 2 : ℕ) : ℝ) := fun d ↦ by
    have hnat := two_mul_choose_two d
    rcases d with _ | d'
    · simp
    · simp only [Nat.add_sub_cancel] at hnat
      have hcast : (2 : ℝ) * (((d' + 1).choose 2 : ℕ) : ℝ) =
          ((d' + 1 : ℕ) : ℝ) * (d' : ℝ) := by exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
  have hsum_choose_eq : ∑ y ∈ V, (G.degree y : ℝ) ^ 2 - 2 * m =
      2 * ∑ y ∈ V, ((G.degree y).choose 2 : ℝ) := by
    calc ∑ y ∈ V, (G.degree y : ℝ) ^ 2 - 2 * m
        = ∑ y ∈ V, (G.degree y : ℝ) ^ 2 - ∑ y ∈ V, (G.degree y : ℝ) := by rw [hsum_deg]
      _ = ∑ y ∈ V, ((G.degree y : ℝ) ^ 2 - (G.degree y : ℝ)) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ y ∈ V, 2 * ((G.degree y).choose 2 : ℝ) :=
          Finset.sum_congr rfl fun y _ ↦ hchoose_real (G.degree y)
      _ = 2 * ∑ y ∈ V, ((G.degree y).choose 2 : ℝ) := (Finset.mul_sum _ _ _).symm
  -- Upper bound on `∑ (deg y).choose 2` via double counting and Reiman on `hypercubeAuxGraph`
  have hdouble : ∑ y ∈ V, ((G.degree y).choose 2 : ℝ) =
      ∑ x ∈ V, (#(hypercubeAuxGraph G x).edgeFinset : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ))
      (sum_card_edgeFinset_hypercubeAuxGraph_eq_sum_choose_degree hG).symm
    push_cast at h
    exact h
  have haux_sum : ∑ x ∈ V, (#(hypercubeAuxGraph G x).edgeFinset : ℝ) ≤
      (2 : ℝ) ^ n * ((3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    calc ∑ x ∈ V, (#(hypercubeAuxGraph G x).edgeFinset : ℝ)
        ≤ ∑ _x ∈ V, ((3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
          Finset.sum_le_sum fun x _ ↦
            reiman_aux_le_rpow hn (free_cycleGraph_four_hypercubeAuxGraph hFree x)
      _ = (2 : ℝ) ^ n * ((3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hV_card]
  -- Combine into `4 * m^2 ≤ 2 * 2^n * m + (3/2) * (2^n)^2 * n^(3/2)`
  have hquad : 4 * m ^ 2 ≤
      2 * (2 : ℝ) ^ n * m + (3 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    have hstep1 : ∑ y ∈ V, (G.degree y : ℝ) ^ 2 ≤
        2 * m + 2 * ((2 : ℝ) ^ n * ((3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2))) := by
      linarith [hsum_choose_eq, hdouble, haux_sum]
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 h2n_nonneg
    nlinarith
  -- Deduce `m ≤ (5 / 2) * 2^(n - 1) * n^(3 / 4)` by comparing squares
  set B : ℝ := (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((3 : ℝ) / 4)
  have h2n_eq : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    rcases n with _ | k
    · omega
    · simp [pow_succ']
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hB_pos : 0 < B := by positivity
  have hrpow_sq : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have h2n_le : (2 : ℝ) ^ n ≤ 2 * B := by
    dsimp only [B]
    rw [h2n_eq]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 1) by positivity]
  have hB_sq : 4 * B ^ 2 = ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    dsimp only [B]
    calc 4 * ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2
        = (2 * (2 : ℝ) ^ (n - 1)) ^ 2 * ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by ring
      _ = ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← h2n_eq, hrpow_sq]
  have hm_le : m ≤ (5 / 2 : ℝ) * B := by
    by_contra! hgt
    have hm_nonneg : 0 ≤ m := by positivity
    have h1 : 2 * (2 : ℝ) ^ n * m ≤ 4 * B * m := by nlinarith
    have h2 : (3 / 2 : ℝ) * ((2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) = 6 * B ^ 2 := by
      linarith [hB_sq]
    nlinarith [sq_nonneg (m - (5 / 2 : ℝ) * B)]
  have hB_eq : B = (n : ℝ) ^ (-(1 : ℝ) / 4) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) :=
    two_pow_mul_rpow_eq_edgeFinset_hypercubeGraph hn
  linarith

/-- **Chung's upper bound on $\mathrm{ex}(Q_n, C_8)$** for `1 ≤ n`:
$$\mathrm{ex}(Q_n, C_8) \le \frac{5}{2} n^{-1/4} |E(Q_n)|.$$ -/
theorem relativeExtremalNumber_hypercubeGraph_cycleGraph_eight_le {n : ℕ} (hn : 1 ≤ n) :
    (relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) : ℝ) ≤
      (5 / 2 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 4) *
        (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
  rw [relativeExtremalNumber_le_iff_of_nonneg _ _ (by positivity)]
  intro F _ hFG hFree
  exact card_edgeFinset_le_chung_of_free_cycleGraph_eight hn hFG hFree

/-- **Chung's quantitative asymptotic bound** (`cycles.tex`, Section 2):
$$\mathrm{ex}(Q_n, C_8) = O\bigl(n^{-1/4} |E(Q_n)|\bigr) \quad (n \to \infty).$$ -/
theorem isBigO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight :
    (fun n : ℕ ↦
      (relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) : ℝ))
      =O[atTop]
    (fun n : ℕ ↦
      (n : ℝ) ^ (-(1 : ℝ) / 4) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ)) := by
  refine IsBigO.of_bound (5 / 2 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle := relativeExtremalNumber_hypercubeGraph_cycleGraph_eight_le hn
  have hnonneg_lhs :
      0 ≤ (relativeExtremalNumber (SimpleGraph.hypercubeGraph n)
        (SimpleGraph.cycleGraph 8) : ℝ) := Nat.cast_nonneg _
  have hnonneg_rhs :
      0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hnonneg_lhs, Real.norm_of_nonneg hnonneg_rhs]
  linarith

/-- **Chung's sublinear Turán theorem in the hypercube** (Chung, 1992; `\label{thm: C10}`):
$$\mathrm{ex}(Q_n, C_8) = o\bigl(|E(Q_n)|\bigr) \quad (n \to \infty).$$ -/
theorem isLittleO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight :
    (fun n : ℕ ↦
      (relativeExtremalNumber (SimpleGraph.hypercubeGraph n) (SimpleGraph.cycleGraph 8) : ℝ))
      =o[atTop]
    (fun n : ℕ ↦ (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ)) := by
  have hbigO := isBigO_relativeExtremalNumber_hypercubeGraph_cycleGraph_eight
  have hexp : (-(1 : ℝ) / 4) = -(1 / 4 : ℝ) := by ring
  have htendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
    simp only [hexp]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlittle : (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ) / 4)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr htendsto
  have hprod :
      (fun n : ℕ ↦
        (n : ℝ) ^ (-(1 : ℝ) / 4) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ))
        =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) * (#(SimpleGraph.hypercubeGraph n).edgeFinset : ℝ)) :=
    hlittle.mul_isBigO (isBigO_refl _ atTop)
  simpa only [one_mul] using hbigO.trans_isLittleO hprod

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete benchmark on $Q_2 \simeq C_4$: since $Q_2$ has only $4$ vertices, it is $C_8$-free
and therefore $\mathrm{ex}(Q_2, C_8) = |E(Q_2)| = 4$. -/
theorem relativeExtremalNumber_hypercubeGraph_two_cycleGraph_eight :
    relativeExtremalNumber (SimpleGraph.hypercubeGraph 2) (SimpleGraph.cycleGraph 8) = 4 := by
  have hne_bot : SimpleGraph.cycleGraph 8 ≠ ⊥ := by
    intro hbot
    have hadj : (SimpleGraph.cycleGraph 8).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  have hFree : (SimpleGraph.cycleGraph 8).Free (SimpleGraph.hypercubeGraph 2) := by
    rintro ⟨c⟩
    have hcard := Fintype.card_le_of_injective c c.injective
    simp [Fintype.card_pi] at hcard
  have heq := (relativeExtremalNumber_eq_card_edgeFinset_iff
    (SimpleGraph.hypercubeGraph 2) hne_bot).mpr hFree
  rw [heq, SimpleGraph.card_edgeFinset_hypercubeGraph]
  decide

/-- Concrete witness for the `H ≠ ⊥` guard in `relativeExtremalNumber_eq_card_edgeFinset_iff`:
on `Fin 0`, `⊥` is not `⊥`-free (`⊥ ⊑ ⊥`), yet `relativeExtremalNumber ⊥ ⊥ = 0 = #⊥.edgeFinset`. -/
theorem relativeExtremalNumber_bot_bot_fin_zero :
    ¬ (⊥ : SimpleGraph (Fin 0)).Free (⊥ : SimpleGraph (Fin 0)) ∧
      relativeExtremalNumber (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 0)) =
        #(⊥ : SimpleGraph (Fin 0)).edgeFinset := by
  refine ⟨not_not.mpr IsContained.rfl, ?_⟩
  have hle := relativeExtremalNumber_le_card_edgeFinset
    (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 0))
  have hle_zero :
      relativeExtremalNumber (⊥ : SimpleGraph (Fin 0)) (⊥ : SimpleGraph (Fin 0)) = 0 :=
    Nat.le_zero.mp (hle.trans_eq (Finset.card_eq_zero.mpr
      (Finset.eq_empty_of_forall_notMem fun _ he ↦ by simp at he)))
  exact hle_zero.trans (Finset.card_eq_zero.mpr
    (Finset.eq_empty_of_forall_notMem fun _ he ↦ by simp at he)).symm

end ChungHypercube

end Papers.arxiv_2603_24515
