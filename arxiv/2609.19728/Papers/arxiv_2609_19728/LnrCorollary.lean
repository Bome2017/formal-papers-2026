module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_19728.BhmTheorem
public import Papers.arxiv_2609_19728.LazySurplus

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Zero-Edge Contraction Comparison, BHM Implies LNR, and Corollary LNR

This module formalizes Section 5 (`\label{sec:lnr}`) and Section 1 (`\label{cor:lnr}`) of
Yinfeng Zhu, "Paths maximize the expected range of graph-indexed random walks"
(`arXiv:2609.19728`):

1. **Zero-edge contraction comparison (`\label{prop:lazy-contraction}`,
   `\label{eq:lazy-contraction}`)**:
   For the uniform lazy model on every finite connected simple graph `G` with `n = d + 1`
   vertices and zero-edge component count `K = componentCount (zeroEdgeSet G g)`,
   `lazy_contraction_comparison` proves `𝔼[b_{K - 1}] ≤ expectedLazyRange (pathGraph n)`, and
   `lazy_contraction_comparison_eq_iff` proves equality holds if and only if `G` is a tree.
   - When `G` is a tree, `uniform_tree_expectation_eq_binomial` gives `K - 1 ~ Bin(d, 2/3)`,
     matching `expectedLazyRange (pathGraph n)` by `\label{eq:lazy-path}`.
   - When `G` contains a cycle, `comparison_of_forest_bound` at `p = 2/3` together with
     `lazyZeroSetPMF_forest_bound`, `lazy_rank_surplus` (`Δ_G ≥ 2 / (7 d)`), and
     `binomialParityError_two_thirds_lt` yields strict inequality.
2. **The implication BHM => LNR (`\label{prop:implication}`, `\label{eq:implication}`)**:
   Assuming the BHM expectation inequality for finite connected bipartite graphs, conditioning on
   the full zero set (`weightedLazyRange_eq_quotient_expectation`) combines with
   `lazy_contraction_comparison` to prove the LNR expectation inequality for every finite connected
   simple graph, strictly on cyclic graphs (`bhm_implies_lnr`).
3. **LNR expectation conjecture (`\label{cor:lnr}`, `\label{eq:lnr}`)**:
   Discharging the hypothesis of `bhm_implies_lnr` with `bhm_expectation_inequality` proves
   `expectedLazyRange G ≤ expectedLazyRange (pathGraph (Fintype.card V))` for every finite
   connected simple graph `G`, with strict inequality whenever `G` contains a cycle
   (`lnr_expectation_inequality`, `lnr_expectation_strict_of_cyclic`).
4. **Domain witness theorems**:
   `k23_bhm_inequality`, `k23_lnr_strict_inequality`, and `k3_lnr_strict_inequality` verify
   joint satisfiability of the main theorem hypotheses on `completeBipartiteGraph (Fin 2) (Fin 3)`
   and `SimpleGraph.completeGraph (Fin 3)`.

## Main declarations

- `Papers.«arxiv-2609.19728».lazy_contraction_comparison`,
  `Papers.«arxiv-2609.19728».lazy_contraction_comparison_eq_iff`
- `Papers.«arxiv-2609.19728».bhm_implies_lnr`
- `Papers.«arxiv-2609.19728».lnr_expectation_inequality`,
  `Papers.«arxiv-2609.19728».lnr_expectation_strict_of_cyclic`
- `Papers.«arxiv-2609.19728».k23_bhm_inequality`,
  `Papers.«arxiv-2609.19728».k23_lnr_strict_inequality`,
  `Papers.«arxiv-2609.19728».k3_lnr_strict_inequality`

## Source correspondence

- `main.tex`, Corollary `\label{cor:lnr}` (`\label{eq:lnr}`).
- `lnr_corollary.tex`, Section 5: Proposition
  `\label{prop:lazy-contraction}` (`\label{eq:lazy-contraction}`), Proposition
  `\label{prop:implication}` (`\label{eq:implication}`), and the proof of
  Corollary `\label{cor:lnr}`.

-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ### 1. Zero-Edge Contraction Comparison (`prop:lazy-contraction`) -/

section LazyContractionComparison

private lemma expectedLazyRange_pathGraph_of_pos {n : ℕ} (hn : 0 < n) :
    expectedLazyRange (pathGraph n) =
      ∑ k ∈ Finset.range n,
        (Nat.choose (n - 1) k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ ((n - 1) - k) *
          walkExpectedRange k := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  simpa using expectedLazyRange_pathGraph d

private lemma lazyZeroSetPMF_sum_eq_avg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (o : V) (φ : ℕ → ℝ) :
    (∑ A ∈ G.edgeFinset.powerset,
        (lazyZeroSetPMF hG o A).toReal * φ ((Fintype.card V - 1) - edgeRank V A)) =
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, φ (componentCount (zeroEdgeSet G g) - 1) := by
  have hpow := sum_powerset_lazyZeroSetPMF_mul hG o
    (fun A ↦ φ ((Fintype.card V - 1) - edgeRank V A))
  rw [hpow]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have : Nonempty V := hG.nonempty
  have hle := componentCount_le_card (zeroEdgeSet G g)
  have hpos := componentCount_pos (zeroEdgeSet G g)
  have hrank : (Fintype.card V - 1) - edgeRank V (zeroEdgeSet G g) =
      componentCount (zeroEdgeSet G g) - 1 := by
    change (Fintype.card V - 1) - (Fintype.card V - componentCount (zeroEdgeSet G g)) =
      componentCount (zeroEdgeSet G g) - 1
    omega
  rw [hrank]

private lemma lazy_contraction_tree_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hTree : G.IsTree) (o : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) =
      expectedLazyRange (pathGraph (Fintype.card V)) := by
  have hpos : 0 < Fintype.card V := by
    have : Nonempty V := hTree.connected.nonempty
    exact Fintype.card_pos
  rw [uniform_tree_expectation_eq_binomial hTree o walkExpectedRange,
    expectedLazyRange_pathGraph_of_pos hpos]
  have hrange : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  rw [hrange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_sub_cancel, show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]

private lemma lazy_contraction_cyclic_strict {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcyc : ¬G.IsAcyclic) (o : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) <
      expectedLazyRange (pathGraph (Fintype.card V)) := by
  classical
  set d := Fintype.card V - 1
  obtain ⟨hd2, hsurp⟩ := lazy_rank_surplus hG hcyc o
  have hd_card : Fintype.card V = d + 1 := by
    have : Nonempty V := hG.nonempty
    have := Fintype.card_pos (α := V)
    omega
  have hsum_rank : (∑ A ∈ G.edgeFinset.powerset,
      (lazyZeroSetPMF hG o A).toReal * (edgeRank V A : ℝ)) =
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, (graphicRank V (zeroEdgeSet G g) : ℝ) :=
    sum_powerset_lazyZeroSetPMF_mul hG o (fun A ↦ (edgeRank V A : ℝ))
  have hcmp := comparison_of_forest_bound G hG d hd_card hd2 (lazyZeroSetPMF hG o)
    (lazyZeroSetPMF_support_subset hG o) (2 / 3) (by norm_num) (by norm_num)
    (fun F hFG hF ↦ by
      simpa only [show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num] using
        lazyZeroSetPMF_forest_bound hG o hFG hF)
  dsimp only at hcmp
  have hwalk_eq : (∑ A ∈ G.edgeFinset.powerset,
      (lazyZeroSetPMF hG o A).toReal * walkExpectedRange (d - edgeRank V A)) =
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) :=
    lazyZeroSetPMF_sum_eq_avg hG o walkExpectedRange
  have hbin_eq : binomialExpectedWalkRange d (2 / 3) =
      expectedLazyRange (pathGraph (Fintype.card V)) := by
    rw [binomialExpectedWalkRange_def, hd_card, expectedLazyRange_pathGraph]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [show (1 - 2 / 3 : ℝ) = 1 / 3 by norm_num]
  have hsurp' : 2 / (7 * (d : ℝ)) ≤
      (∑ A ∈ G.edgeFinset.powerset,
        (lazyZeroSetPMF hG o A).toReal * (edgeRank V A : ℝ)) -
      (1 - 2 / 3 : ℝ) * d := by
    rw [hsum_rank]
    linarith
  have hstep_pos : 0 < envelopeStep d := envelopeStep_pos hd2
  have hmul : 2 * envelopeStep d / (7 * (d : ℝ)) ≤
      ((∑ A ∈ G.edgeFinset.powerset,
        (lazyZeroSetPMF hG o A).toReal * (edgeRank V A : ℝ)) -
      (1 - 2 / 3 : ℝ) * d) * envelopeStep d := by
    rw [show 2 * envelopeStep d / (7 * (d : ℝ)) = (2 / (7 * (d : ℝ))) * envelopeStep d by ring]
    exact mul_le_mul_of_nonneg_right hsurp' hstep_pos.le
  have hbud := binomialParityError_two_thirds_lt hd2
  have hpar_nonneg : 0 ≤ ∑ A ∈ G.edgeFinset.powerset,
      (lazyZeroSetPMF hG o A).toReal * parityError (d - edgeRank V A) :=
    Finset.sum_nonneg fun A _ ↦ mul_nonneg ENNReal.toReal_nonneg (parityError_nonneg _)
  linarith

/-- Zero-edge contraction comparison (`\label{prop:lazy-contraction}`,
`\label{eq:lazy-contraction}`): in the uniform lazy model on any finite connected simple graph `G`
on `n` vertices, `𝔼[b_{K - 1}] ≤ expectedLazyRange (pathGraph n)`. -/
theorem lazy_contraction_comparison {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) ≤
      expectedLazyRange (pathGraph (Fintype.card V)) := by
  by_cases hacyc : G.IsAcyclic
  · exact (lazy_contraction_tree_eq ⟨hG, hacyc⟩ o).le
  · exact (lazy_contraction_cyclic_strict hG hacyc o).le

/-- Strict inequality in `lazy_contraction_comparison` when `G` contains a cycle. -/
theorem lazy_contraction_comparison_strict {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcyc : ¬G.IsAcyclic) (o : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) <
      expectedLazyRange (pathGraph (Fintype.card V)) :=
  lazy_contraction_cyclic_strict hG hcyc o

/-- Equality characterization in `lazy_contraction_comparison`: equality holds if and only if `G`
is a tree. -/
theorem lazy_contraction_comparison_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (o : V) :
    ((lazyHeights G o).card : ℝ)⁻¹ *
          ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) =
        expectedLazyRange (pathGraph (Fintype.card V)) ↔
      G.IsTree := by
  refine ⟨fun heq ↦ ?_, fun hTree ↦ lazy_contraction_tree_eq hTree o⟩
  by_contra hntree
  have hcyc : ¬G.IsAcyclic := fun hacyc ↦ hntree ⟨hG, hacyc⟩
  exact absurd heq (lazy_contraction_cyclic_strict hG hcyc o).ne

end LazyContractionComparison

/-! ### 2. The Implication `BHM => LNR` and Corollary LNR (`prop:implication`, `cor:lnr`) -/

section LnrCorollary

universe u

/-- Conditional implication (`\label{prop:implication}`, `\label{eq:implication}`): if the BHM
expectation inequality holds for all finite connected bipartite simple graphs, then the LNR
expectation inequality holds for `G`, and strictly if `G` contains a cycle. -/
theorem bhm_implies_lnr {V : Type u} [Fintype V] (G : SimpleGraph V) (hG : G.Connected)
    (hBHM : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
      H.Connected → H.IsBipartite →
      expectedStandardRange H ≤ expectedStandardRange (pathGraph (Fintype.card U))) :
    expectedLazyRange G ≤ expectedLazyRange (pathGraph (Fintype.card V)) ∧
      (¬G.IsAcyclic →
        expectedLazyRange G < expectedLazyRange (pathGraph (Fintype.card V))) := by
  classical
  have : Nonempty V := hG.nonempty
  obtain ⟨o⟩ := hG.nonempty
  have hquot : expectedLazyRange G =
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o,
          expectedStandardRange (quotientGraph G (zeroEdgeSet G g)) := by
    rw [expectedLazyRange_eq hG o]
    have hw := weightedLazyRange_eq_quotient_expectation hG o (fun _ ↦ (1 : ℝ))
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hw
    exact hw
  have hstep : ((lazyHeights G o).card : ℝ)⁻¹ *
      ∑ g ∈ lazyHeights G o,
        expectedStandardRange (quotientGraph G (zeroEdgeSet G g)) ≤
      ((lazyHeights G o).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights G o, walkExpectedRange (componentCount (zeroEdgeSet G g) - 1) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg ↦ ?_) (by positivity)
    have hconnQ := quotientGraph_connected hG (zeroEdgeSet G g)
    have hbipQ := quotientGraph_isBipartite_of_zeroEdgeSet hG ⟨g, hg, rfl⟩
    have hb := hBHM (quotientGraph G (zeroEdgeSet G g)) hconnQ hbipQ
    have hpos : 0 < componentCount (zeroEdgeSet G g) := componentCount_pos _
    have hcard_c : Fintype.card (edgeSubgraph (zeroEdgeSet G g)).ConnectedComponent =
        (componentCount (zeroEdgeSet G g) - 1) + 1 := by
      rw [← componentCount_def (zeroEdgeSet G g)]
      omega
    rw [hcard_c, expectedStandardRange_pathGraph] at hb
    exact hb
  rw [← hquot] at hstep
  refine ⟨hstep.trans (lazy_contraction_comparison hG o), fun hcyc ↦ ?_⟩
  exact hstep.trans_lt (lazy_contraction_comparison_strict hG hcyc o)

/-- LNR expectation inequality (`\label{cor:lnr}`, `\label{eq:lnr}`): every finite connected
simple graph `G` on `n` vertices satisfies `expectedLazyRange G ≤ expectedLazyRange (pathGraph n)`.
-/
theorem lnr_expectation_inequality {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    expectedLazyRange G ≤ expectedLazyRange (pathGraph (Fintype.card V)) :=
  (bhm_implies_lnr G hG (fun H hH hbip ↦ bhm_expectation_inequality.{u} H hH hbip)).1

/-- Strict LNR expectation inequality (`\label{cor:lnr}`): if a finite connected simple graph `G`
contains a cycle, then `expectedLazyRange G < expectedLazyRange (pathGraph (Fintype.card V))`. -/
theorem lnr_expectation_strict_of_cyclic {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcyc : ¬G.IsAcyclic) :
    expectedLazyRange G < expectedLazyRange (pathGraph (Fintype.card V)) :=
  (bhm_implies_lnr G hG (fun H hH hbip ↦ bhm_expectation_inequality.{u} H hH hbip)).2 hcyc

end LnrCorollary

/-! ### 3. Domain Witness Instantiations (`K_{2,3}` and `K_3`) -/

section DomainWitnesses

private lemma k23_connected : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected := by
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  rcases x with a | b <;> rcases y with c | d
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
      (Sum.inl a) (Sum.inr 0))).trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
      (Sum.inr 0) (Sum.inl c)))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
      (Sum.inr b) (Sum.inl 0))).trans
      (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj
      (Sum.inl 0) (Sum.inr d)))

private lemma k23_not_isAcyclic : ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsAcyclic := by
  intro hacyc
  let p : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inl 0) (Sum.inl 0) :=
    Walk.cons (v := Sum.inr 0) (by simp)
      (Walk.cons (v := Sum.inl 1) (by simp)
        (Walk.cons (v := Sum.inr 1) (by simp)
          (Walk.cons (v := Sum.inl 0) (by simp) Walk.nil)))
  have hp : p.IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [p]
  exact (SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp hacyc p) hp

private lemma k3_connected : (completeGraph (Fin 3)).Connected := by
  refine SimpleGraph.Connected.mk fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable hab

private lemma k3_not_isAcyclic : ¬ (completeGraph (Fin 3)).IsAcyclic := by
  intro hacyc
  let p : (completeGraph (Fin 3)).Walk (0 : Fin 3) 0 :=
    Walk.cons (v := (1 : Fin 3)) (by decide)
      (Walk.cons (v := (2 : Fin 3)) (by decide)
        (Walk.cons (v := (0 : Fin 3)) (by decide) Walk.nil))
  have hp : p.IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [p]
  exact (SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp hacyc p) hp

/-- Concrete domain witness for `bhm_expectation_inequality` on the running example `K_{2,3}`
(`example_setup.tex`). -/
theorem k23_bhm_inequality :
    expectedStandardRange (completeBipartiteGraph (Fin 2) (Fin 3)) ≤
      expectedStandardRange (pathGraph 5) := by
  have h := bhm_expectation_inequality (completeBipartiteGraph (Fin 2) (Fin 3))
    k23_connected (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 2) (Fin 3))
  rwa [show Fintype.card (Fin 2 ⊕ Fin 3) = 5 by decide] at h

/-- Concrete domain witness for `lnr_expectation_strict_of_cyclic` on the running example
`K_{2,3}` (`example_lnr.tex`). -/
theorem k23_lnr_strict_inequality :
    expectedLazyRange (completeBipartiteGraph (Fin 2) (Fin 3)) <
      expectedLazyRange (pathGraph 5) := by
  have h := lnr_expectation_strict_of_cyclic (completeBipartiteGraph (Fin 2) (Fin 3))
    k23_connected k23_not_isAcyclic
  rwa [show Fintype.card (Fin 2 ⊕ Fin 3) = 5 by decide] at h

/-- Concrete domain witness for `lnr_expectation_strict_of_cyclic` on the non-bipartite
cyclic graph `K_3`. -/
theorem k3_lnr_strict_inequality :
    expectedLazyRange (completeGraph (Fin 3)) < expectedLazyRange (pathGraph 3) := by
  have h := lnr_expectation_strict_of_cyclic (completeGraph (Fin 3))
    k3_connected k3_not_isAcyclic
  rwa [show Fintype.card (Fin 3) = 3 by decide] at h

end DomainWitnesses

end Papers.arxiv_2609_19728

end
