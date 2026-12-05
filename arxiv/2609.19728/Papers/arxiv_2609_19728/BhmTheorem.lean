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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2609_19728.BhmSurplus
public import Papers.arxiv_2609_19728.PathEnvelope
public import Papers.arxiv_2609_19728.TreeIncrements

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Single-Class Comparison, Path Decimation, and the BHM Expectation Theorem

This module completes the proof of Theorem `\label{thm:bhm}` (the Benjamini–Häggström–Mossel
expectation conjecture) from Section 4.3 of Yinfeng Zhu, "Paths maximize the expected range of
graph-indexed random walks" (`arXiv:2609.19728`):

1. **Single-class comparison (`\label{prop:single-class}`, `\label{eq:single-class}`)**:
   For a connected bipartite graph `G` on at least two vertices with bipartition `(B, W)`,
   `d = |B| - 1`, and zero-edge component count `K = componentCount (zeroEdgeSet (auxGraph G B) g)`
   under the single-class marginal `auxZeroSetPMF`,
   `single_class_comparison` proves `𝔼[b_{K-1}] ≤ binomialExpectedWalkRange d (1/2)`, with
   strict inequality when `auxGraph G B` contains a cycle.
2. **Concavity and balancing (`\label{eq:balance}`)**:
   Writing `t j = binomialExpectedWalkRange j (1/2)`, fair-Bernoulli step coupling expresses
   `t (j + 1) - t j = (1/2) * 𝔼[b_{Y_{j,1/2}+1} - b_{Y_{j,1/2}}]`, from which discrete concavity
   of `b` yields nonincreasing increments of `t` (`binomialHalf_concave`) and the balancing bound
   `t (a - 1) + t (b - 1) ≤ t ((n - 2)/2) + t ((n - 1)/2)` (`binomialHalf_balance`).
3. **Path decimation identity (`\label{eq:path-decimation}`)**:
   Applying the exact decimation identity `expectedStandardRange_eq_one_add_decimation` to
   `pathGraph (n + 2)` (whose auxiliary graphs are paths with uniform edge parameter `λ_e = 2`
   and whose zero-edge quotients are again paths) proves
   `walkExpectedRange (n + 1) = 1 + t (n / 2) + t ((n + 1) / 2)`
   (`walkExpectedRange_path_decimation`).
4. **BHM expectation theorem (`\label{thm:bhm}`, `\label{eq:bhm}`)**:
   Strong induction on `Fintype.card V` establishes
   `expectedStandardRange G ≤ expectedStandardRange (pathGraph (Fintype.card V))` for every
   finite connected bipartite simple graph `G` (`bhm_expectation_inequality`), together with the
   bipartition-size refinement `expectedStandardRange G ≤ 1 + t (|B| - 1) + t (|W| - 1)`.

## Main declarations

- `Papers.«arxiv-2609.19728».single_class_comparison`,
  `Papers.«arxiv-2609.19728».single_class_comparison_strict`
- `Papers.«arxiv-2609.19728».binomialHalf_succ_sub`,
  `Papers.«arxiv-2609.19728».binomialHalf_concave`,
  `Papers.«arxiv-2609.19728».binomialHalf_balance`
- `Papers.«arxiv-2609.19728».walkExpectedRange_path_decimation`
- `Papers.«arxiv-2609.19728».bhm_expectation_partition_bound`,
  `Papers.«arxiv-2609.19728».bhm_expectation_inequality`

## Source correspondence

- `main.tex`, Theorem `\label{thm:bhm}` (`\label{eq:bhm}`).
- `bhm_proof.tex`, Section 4.3: Proposition
  `\label{prop:single-class}` (`\label{eq:single-class}`), `\label{eq:partition-bound}`,
  `\label{eq:balance}`, `\label{eq:path-decimation}`, and the proof of Theorem `\label{thm:bhm}`.

-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ### 1. Single-Class Comparison (`prop:single-class`) -/

section SingleClassComparison

private lemma one_sub_one_half_pow_eq (d k : ℕ) :
    (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (d - k) =
      (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (d - k) := by
  norm_num

private lemma auxZeroSetPMF_sum_eq_weighted_avg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (φ : ℕ → ℝ) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          φ ((Fintype.card B - 1) - edgeRank B A)) =
      (∑ g ∈ lazyHeights (auxGraph G B) b₀, (2 : ℝ) ^ constNeighborCount G W g)⁻¹ *
        ∑ g ∈ lazyHeights (auxGraph G B) b₀,
          (2 : ℝ) ^ constNeighborCount G W g *
            φ (componentCount (zeroEdgeSet (auxGraph G B) g) - 1) := by
  classical
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  let hZ := auxZeroSetWeight_sum_pos G hG hBW hcard b₀
  let μ₀ := weightedLazyPMF b₀ (auxZeroSetWeight G B W)
    (fun A ↦ (auxZeroSetWeight_pos G B W A).le) hZ
  have hsum_pmf : (∑ A ∈ S.edgeFinset.powerset,
      (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
        φ ((Fintype.card B - 1) - edgeRank B A)) =
      ∑ g ∈ lazyHeights S b₀,
        (μ₀ g).toReal * φ ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
    have hcongr : ∀ A : Finset (Sym2 B),
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal =
          ∑ g ∈ (lazyHeights S b₀).filter (fun g ↦ zeroEdgeSet S g = A), (μ₀ g).toReal := by
      intro A
      have htsum : auxZeroSetPMF G hG hBW hcard b₀ A =
          ∑ g ∈ lazyHeights S b₀, if A = zeroEdgeSet S g then μ₀ g else 0 := by
        rw [auxZeroSetPMF_def, PMF.map_apply]
        refine (tsum_eq_sum fun g hg ↦ ?_).trans (Finset.sum_congr rfl fun g _ ↦ by
          by_cases h : A = zeroEdgeSet S g
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h])
        have hzero : μ₀ g = 0 := by rw [weightedLazyPMF_apply, ite_eq_right hg]
        by_cases h : A = zeroEdgeSet S g
        · rw [ite_eq_left h]; exact hzero
        · rw [ite_eq_right h]
      have hne_top : ∀ g ∈ lazyHeights S b₀,
          (if A = zeroEdgeSet S g then μ₀ g else 0) ≠ ⊤ := fun g _ ↦ by
        by_cases h : A = zeroEdgeSet S g
        · rw [ite_eq_left h]; exact PMF.apply_ne_top μ₀ g
        · rw [ite_eq_right h]; exact ENNReal.zero_ne_top
      rw [htsum, ENNReal.toReal_sum hne_top, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      by_cases h : zeroEdgeSet S g = A
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · have h' : A ≠ zeroEdgeSet S g := fun heq ↦ h heq.symm
        rw [ite_eq_right h', ite_eq_right h, ENNReal.toReal_zero]
    have hLHS : (∑ A ∈ S.edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          φ ((Fintype.card B - 1) - edgeRank B A)) =
        ∑ A ∈ S.edgeFinset.powerset,
          ∑ g ∈ (lazyHeights S b₀).filter (fun g ↦ zeroEdgeSet S g = A),
            (μ₀ g).toReal * φ ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [hcongr A, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hLHS]
    exact Finset.sum_fiberwise_of_maps_to
      (fun g _ ↦ Finset.mem_powerset.mpr (zeroEdgeSet_subset S g)) _
  have hden : (∑ g ∈ lazyHeights S b₀, auxZeroSetWeight G B W (zeroEdgeSet S g)) =
      ∑ g ∈ lazyHeights S b₀, (2 : ℝ) ^ constNeighborCount G W g :=
    Finset.sum_congr rfl fun g _ ↦ auxZeroSetWeight_zeroEdgeSet hBW g
  rw [hsum_pmf, ← hden, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hμ : (μ₀ g).toReal =
      (∑ g' ∈ lazyHeights S b₀, auxZeroSetWeight G B W (zeroEdgeSet S g'))⁻¹ *
        (2 : ℝ) ^ constNeighborCount G W g := by
    rw [weightedLazyPMF_apply, ite_eq_left hg,
      ENNReal.toReal_ofReal (div_nonneg (auxZeroSetWeight_pos G B W _).le hZ.le),
      auxZeroSetWeight_zeroEdgeSet hBW g, div_eq_inv_mul]
  have hrank : (Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g) =
      componentCount (zeroEdgeSet S g) - 1 := by
    have : Nonempty B := hS.nonempty
    have hle := componentCount_le_card (zeroEdgeSet S g)
    have hpos := componentCount_pos (zeroEdgeSet S g)
    change (Fintype.card B - 1) - (Fintype.card B - componentCount (zeroEdgeSet S g)) =
      componentCount (zeroEdgeSet S g) - 1
    omega
  rw [hμ, hrank, mul_assoc]

private lemma bipartite_aux_tree_comparison {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hacyc : (auxGraph G B).IsAcyclic) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A)) ≤
      binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) := by
  classical
  rw [auxZeroSetPMF_sum_eq_weighted_avg G hG hBW hcard b₀ walkExpectedRange]
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  have hTree : S.IsTree := ⟨hS, hacyc⟩
  have hBip : (bipartiteAuxGraph G B).IsBipartite := hTree.isBipartite
  let lam := bipartiteAuxEdgeLambda G B W
  have hfin_eq : (bipartiteAuxGraph G B).edgeFinset = S.edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    rfl
  have hfac : ∀ g ∈ lazyHeights S b₀,
      (2 : ℝ) ^ constNeighborCount G W g =
        (2 : ℝ) ^ singleNeighborCount G B W * treeEdgeProdWeight S lam g := by
    intro g hg
    have h2pow := two_pow_constNeighborCount_eq G B W hBW hBip g
      ((mem_lazyHeights_iff hS).mp hg).2
    have htree : treeEdgeProdWeight S lam g =
        ∏ e ∈ (bipartiteAuxGraph G B).edgeFinset, edgeWeightOnPair lam g e := by
      rw [treeEdgeProdWeight_eq_prod_edgeWeightOnPair S lam hg, hfin_eq]
    rw [h2pow, htree]
  have hpos2 : (2 : ℝ) ^ singleNeighborCount G B W ≠ 0 := by positivity
  have hnum : (∑ g ∈ lazyHeights S b₀,
      (2 : ℝ) ^ constNeighborCount G W g *
        walkExpectedRange (componentCount (zeroEdgeSet S g) - 1)) =
      (2 : ℝ) ^ singleNeighborCount G B W *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [hfac g hg, mul_assoc]
  have hden : (∑ g ∈ lazyHeights S b₀, (2 : ℝ) ^ constNeighborCount G W g) =
      (2 : ℝ) ^ singleNeighborCount G B W *
        ∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ hfac g hg
  rw [hden, hnum, mul_inv]
  have hcancel : ((2 : ℝ) ^ singleNeighborCount G B W)⁻¹ *
      (∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g)⁻¹ *
      ((2 : ℝ) ^ singleNeighborCount G B W *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1)) =
      (∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g)⁻¹ *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1) := by
    field_simp
  rw [hcancel]
  have hlam : ∀ e ∈ S.edgeFinset, 2 ≤ lam e := fun e he ↦
    two_le_bipartiteAuxEdgeLambda_of_mem_edgeFinset hBW hBip (hfin_eq ▸ he)
  have hle := weighted_tree_expectation_le_half hTree b₀ lam hlam walkExpectedRange_monotone
  rw [binomialExpectedWalkRange_def]
  have hrange : Fintype.card B = (Fintype.card B - 1) + 1 := by
    have : Nonempty B := hS.nonempty
    have := Fintype.card_pos (α := B)
    omega
  refine hle.trans_eq ?_
  rw [hrange]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Nat.add_sub_cancel]

private lemma single_class_comparison_strict_of_cyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hcyc : ¬ (auxGraph G B).IsAcyclic) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A)) <
      binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) := by
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  obtain ⟨hd2, hBcard, hsurp⟩ := bhm_rank_surplus G hG hBW hcard b₀ hcyc
  set d := Fintype.card B - 1
  have hcmp := comparison_of_forest_bound S hS d hBcard hd2
    (auxZeroSetPMF G hG hBW hcard b₀) (auxZeroSetPMF_support_subset G hG hBW hcard b₀)
    (1 / 2) (by norm_num) (by norm_num)
    (fun F hFG hF ↦ by
      simpa only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using
        auxZeroSetPMF_forest_bound G hG hBW hcard b₀ hFG hF)
  dsimp only at hcmp
  have hsurp' : (2 * (d : ℝ))⁻¹ ≤
      (∑ A ∈ S.edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (edgeRank B A : ℝ)) -
      (1 - 1 / 2 : ℝ) * d := by
    rw [← one_div]; linarith
  have hstep_pos : 0 < envelopeStep d := envelopeStep_pos hd2
  have hmul : envelopeStep d / (2 * d) ≤
      ((∑ A ∈ S.edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (edgeRank B A : ℝ)) -
      (1 - 1 / 2 : ℝ) * d) * envelopeStep d := by
    rw [div_eq_mul_inv, mul_comm (envelopeStep d)]
    exact mul_le_mul_of_nonneg_right hsurp' hstep_pos.le
  have hbud := binomialParityError_half_lt hd2
  have hpar_nonneg : 0 ≤ ∑ A ∈ S.edgeFinset.powerset,
      (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * parityError (d - edgeRank B A) :=
    Finset.sum_nonneg fun A _ ↦ mul_nonneg ENNReal.toReal_nonneg (parityError_nonneg _)
  linarith

/-- Single-class comparison (`\label{prop:single-class}`, `\label{eq:single-class}`): for either
bipartition class `B` with `d = |B| - 1` and zero-edge component count `K`, the expectation of
`walkExpectedRange (K - 1)` under `auxZeroSetPMF` is at most `binomialExpectedWalkRange d (1/2)`.
-/
theorem single_class_comparison {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A)) ≤
      binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) := by
  by_cases hacyc : (auxGraph G B).IsAcyclic
  · exact bipartite_aux_tree_comparison G hG hBW hcard b₀ hacyc
  · exact (single_class_comparison_strict_of_cyclic G hG hBW hcard b₀ hacyc).le

/-- Strict single-class comparison: if `auxGraph G B` contains a cycle, the inequality in
`single_class_comparison` is strict. -/
theorem single_class_comparison_strict {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hcyc : ¬ (auxGraph G B).IsAcyclic) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A)) <
      binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) :=
  single_class_comparison_strict_of_cyclic G hG hBW hcard b₀ hcyc

end SingleClassComparison

/-! ### 2. Concavity and Balancing of `binomialExpectedWalkRange j (1 / 2)` -/

section BinomialBalance

private lemma binomialHalf_term_eq (j : ℕ) (f : ℕ → ℝ) {k : ℕ} (hk : k ≤ j) :
    (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * f k =
      (2 : ℝ)⁻¹ ^ j * ((Nat.choose j k : ℝ) * f k) := by
  have h12 : (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h12, hhalf]
  calc
    (Nat.choose j k : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ (j - k) * f k
        = (2 : ℝ)⁻¹ ^ (k + (j - k)) * ((Nat.choose j k : ℝ) * f k) := by rw [pow_add]; ring
    _ = (2 : ℝ)⁻¹ ^ j * ((Nat.choose j k : ℝ) * f k) := by rw [Nat.add_sub_of_le hk]

private lemma binomialHalf_sum_eq (j : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * f k) =
      (2 : ℝ)⁻¹ ^ j * ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * f k := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk ↦
    binomialHalf_term_eq j f (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private lemma sum_choose_succ_mul (j : ℕ) (φ : ℕ → ℝ) :
    (∑ k ∈ Finset.range (j + 2), (Nat.choose (j + 1) k : ℝ) * φ k) =
      (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * φ k) +
        ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * φ (k + 1) := by
  rw [Finset.sum_range_succ' (fun k ↦ (Nat.choose (j + 1) k : ℝ) * φ k) (j + 1)]
  rw [Finset.sum_range_succ' (fun k ↦ (Nat.choose j k : ℝ) * φ k) j]
  rw [Finset.sum_range_succ (fun k ↦ (Nat.choose j k : ℝ) * φ (k + 1)) j]
  have hsplit : (∑ k ∈ Finset.range (j + 1), (Nat.choose (j + 1) (k + 1) : ℝ) * φ (k + 1)) =
      (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * φ (k + 1)) +
        ∑ k ∈ Finset.range (j + 1), (Nat.choose j (k + 1) : ℝ) * φ (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hsplit]
  rw [Finset.sum_range_succ (fun k ↦ (Nat.choose j k : ℝ) * φ (k + 1)) j]
  rw [Finset.sum_range_succ (fun k ↦ (Nat.choose j (k + 1) : ℝ) * φ (k + 1)) j]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.choose_succ_self, Nat.cast_zero,
    Nat.cast_one, one_mul, zero_mul, add_zero]
  ring

/-- Fair-Bernoulli step coupling formula for `t_j = binomialExpectedWalkRange j (1/2)`:
`t_{j+1} - t_j = (1/2) * 𝔼[b_{Y_{j,1/2}+1} - b_{Y_{j,1/2}}]`. -/
theorem binomialHalf_succ_sub (j : ℕ) :
    binomialExpectedWalkRange (j + 1) (1 / 2) - binomialExpectedWalkRange j (1 / 2) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) *
          (walkExpectedRange (k + 1) - walkExpectedRange k) := by
  rw [binomialExpectedWalkRange_def, binomialExpectedWalkRange_def,
    binomialHalf_sum_eq (j + 1) walkExpectedRange, binomialHalf_sum_eq j walkExpectedRange,
    binomialHalf_sum_eq j (fun k ↦ walkExpectedRange (k + 1) - walkExpectedRange k),
    sum_choose_succ_mul j walkExpectedRange, pow_succ']
  have hsplit : (∑ k ∈ Finset.range (j + 1),
      (Nat.choose j k : ℝ) * (walkExpectedRange (k + 1) - walkExpectedRange k)) =
      (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * walkExpectedRange (k + 1)) -
        (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * walkExpectedRange k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  ring

/-- Discrete concavity of `j ↦ binomialExpectedWalkRange j (1/2)`: its increments are
nonincreasing. -/
theorem binomialHalf_concave (j : ℕ) :
    binomialExpectedWalkRange (j + 2) (1 / 2) - binomialExpectedWalkRange (j + 1) (1 / 2) ≤
      binomialExpectedWalkRange (j + 1) (1 / 2) - binomialExpectedWalkRange j (1 / 2) := by
  rw [binomialHalf_succ_sub (j + 1), binomialHalf_succ_sub j]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let δ : ℕ → ℝ := fun k ↦ walkExpectedRange (k + 1) - walkExpectedRange k
  have hsum : (∑ k ∈ Finset.range (j + 2),
      (Nat.choose (j + 1) k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j + 1 - k) * δ k) =
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * δ k) +
      (1 / 2 : ℝ) * (∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * δ (k + 1)) := by
    rw [binomialHalf_sum_eq (j + 1) δ, binomialHalf_sum_eq j δ,
      binomialHalf_sum_eq j (fun k ↦ δ (k + 1)), sum_choose_succ_mul j δ, pow_succ']
    ring
  have hle_term : (∑ k ∈ Finset.range (j + 1),
      (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * δ (k + 1)) ≤
      ∑ k ∈ Finset.range (j + 1),
        (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) * δ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hconc := walkExpectedRange_concave k
    have hnonneg : 0 ≤ (Nat.choose j k : ℝ) * (1 / 2 : ℝ) ^ k * (1 - 1 / 2 : ℝ) ^ (j - k) := by
      positivity
    exact mul_le_mul_of_nonneg_left hconc hnonneg
  rw [hsum]
  linarith

private lemma concave_step_shift {f : ℕ → ℝ} (hf : ∀ m, f (m + 2) - f (m + 1) ≤ f (m + 1) - f m) :
    ∀ k x y : ℕ, x ≤ y → f (y + k) - f y ≤ f (x + k) - f x := by
  intro k
  induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro x y hxy
    have h1 : f (y + (k + 1)) - f (y + k) ≤ f (x + (k + 1)) - f (x + k) := by
      induction hxy with
      | refl => exact le_rfl
      | @step m _ ih' =>
        have hstep := hf (m + k)
        have h2 : f (m + 1 + (k + 1)) - f (m + 1 + k) ≤ f (m + (k + 1)) - f (m + k) := by
          rw [show m + 1 + (k + 1) = m + k + 2 by omega,
            show m + 1 + k = m + k + 1 by omega,
            show m + (k + 1) = m + k + 1 by omega]
          exact hstep
        exact h2.trans ih'
    have h2 := ih x y hxy
    linarith

/-- Balancing inequality (`\label{eq:balance}`): for any `u v : ℕ`,
`t_u + t_v ≤ t_{(u+v)/2} + t_{(u+v+1)/2}`. -/
theorem binomialHalf_balance (u v : ℕ) :
    binomialExpectedWalkRange u (1 / 2) + binomialExpectedWalkRange v (1 / 2) ≤
      binomialExpectedWalkRange ((u + v) / 2) (1 / 2) +
        binomialExpectedWalkRange ((u + v + 1) / 2) (1 / 2) := by
  let t : ℕ → ℝ := fun j ↦ binomialExpectedWalkRange j (1 / 2)
  change t u + t v ≤ t ((u + v) / 2) + t ((u + v + 1) / 2)
  have hshift := concave_step_shift (f := t) binomialHalf_concave
  wlog huv : u ≤ v generalizing u v
  · rw [add_comm (t u) (t v), add_comm u v]
    exact this v u (le_of_not_ge huv)
  set m := (u + v) / 2
  set M := (u + v + 1) / 2
  have hm_ge : u ≤ m := by omega
  have hM_le : M ≤ v := by omega
  have hk : m - u = v - M := by omega
  have hle := hshift (m - u) u M (by omega : u ≤ M)
  rw [Nat.add_sub_of_le hm_ge, hk, Nat.add_sub_of_le hM_le] at hle
  linarith

end BinomialBalance

/-! ### 3. Path Decimation Identity (`eq:path-decimation`) -/

section PathDecimation

private def evenVerts (n : ℕ) : Set (Fin (n + 2)) :=
  {i | Even i.1}

private def oddVerts (n : ℕ) : Set (Fin (n + 2)) :=
  {i | Odd i.1}

private lemma pathGraph_isBipartiteWith (n : ℕ) :
    (pathGraph (n + 2)).IsBipartiteWith (evenVerts n) (oddVerts n) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro i hi1 hi2
    exact (Nat.not_odd_iff_even.mpr hi1) hi2
  · intro i j hij
    rw [pathGraph_adj] at hij
    rcases hij with hij | hij
    · rcases Nat.even_or_odd i.1 with hi | hi
      · left; exact ⟨hi, by simp [oddVerts, ← hij, hi]⟩
      · right; exact ⟨hi, by simp [evenVerts, ← hij, hi]⟩
    · rcases Nat.even_or_odd j.1 with hj | hj
      · right; exact ⟨by simp [oddVerts, ← hij, hj], hj⟩
      · left; exact ⟨by simp [evenVerts, ← hij, hj], hj⟩

private def evenIso (n : ℕ) : evenVerts n ≃ Fin ((n + 1) / 2 + 1) where
  toFun i := ⟨i.1.1 / 2, by
    have hi := i.1.2
    omega⟩
  invFun k := ⟨⟨2 * k.1, by
    have hk := k.2
    omega⟩, ⟨k.1, by ring⟩⟩
  left_inv i := by
    ext1; apply Fin.ext
    rcases i.2 with ⟨r, hr⟩
    change i.1.1 = r + r at hr
    dsimp
    omega
  right_inv k := by
    ext1
    dsimp
    omega

private def oddIso (n : ℕ) : oddVerts n ≃ Fin (n / 2 + 1) where
  toFun i := ⟨i.1.1 / 2, by
    have hi := i.1.2
    rcases i.2 with ⟨r, hr⟩
    change i.1.1 = 2 * r + 1 at hr
    omega⟩
  invFun k := ⟨⟨2 * k.1 + 1, by
    have hk := k.2
    omega⟩, ⟨k.1, by ring⟩⟩
  left_inv i := by
    ext1; apply Fin.ext
    rcases i.2 with ⟨r, hr⟩
    change i.1.1 = 2 * r + 1 at hr
    dsimp
    omega
  right_inv k := by
    ext1
    dsimp
    omega

private lemma auxGraph_pathGraph_even_iso (n : ℕ) :
    Nonempty (auxGraph (pathGraph (n + 2)) (evenVerts n) ≃g pathGraph ((n + 1) / 2 + 1)) := by
  refine ⟨{ toEquiv := evenIso n, map_rel_iff' := ?_ }⟩
  intro a b
  rw [pathGraph_adj, auxGraph_adj]
  rcases a.2 with ⟨ra, hra⟩
  rcases b.2 with ⟨rb, hrb⟩
  have h1a : a.1.1 = 2 * ra := by change a.1.1 = ra + ra at hra; omega
  have h1b : b.1.1 = 2 * rb := by change b.1.1 = rb + rb at hrb; omega
  constructor
  · rintro (h | h)
    · have hab_val : a.1.1 + 2 = b.1.1 := by dsimp [evenIso] at h; omega
      have ha_lt : a.1.1 + 1 < n + 2 := by have := b.1.2; omega
      let w : Fin (n + 2) := ⟨a.1.1 + 1, ha_lt⟩
      refine ⟨fun heq ↦ by rw [heq] at hab_val; omega, w, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩; change a.1.1 + 1 = r + r at hr; omega
      · rw [pathGraph_adj]; left; rfl
      · rw [pathGraph_adj]; right; dsimp [w]; omega
    · have hba_val : b.1.1 + 2 = a.1.1 := by dsimp [evenIso] at h; omega
      have hb_lt : b.1.1 + 1 < n + 2 := by have := a.1.2; omega
      let w : Fin (n + 2) := ⟨b.1.1 + 1, hb_lt⟩
      refine ⟨fun heq ↦ by rw [heq] at hba_val; omega, w, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩; change b.1.1 + 1 = r + r at hr; omega
      · rw [pathGraph_adj]; right; dsimp [w]; omega
      · rw [pathGraph_adj]; left; rfl
  · rintro ⟨hne, w, _, haw, hbw⟩
    rw [pathGraph_adj] at haw hbw
    have hne_val : a.1.1 ≠ b.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
    dsimp [evenIso]
    rcases haw with haw | haw <;> rcases hbw with hbw | hbw <;> omega

private lemma auxGraph_pathGraph_odd_iso (n : ℕ) :
    Nonempty (auxGraph (pathGraph (n + 2)) (oddVerts n) ≃g pathGraph (n / 2 + 1)) := by
  refine ⟨{ toEquiv := oddIso n, map_rel_iff' := ?_ }⟩
  intro a b
  rw [pathGraph_adj, auxGraph_adj]
  rcases a.2 with ⟨ra, hra⟩
  rcases b.2 with ⟨rb, hrb⟩
  have h1a : a.1.1 = 2 * ra + 1 := hra
  have h1b : b.1.1 = 2 * rb + 1 := hrb
  constructor
  · rintro (h | h)
    · have hab_val : a.1.1 + 2 = b.1.1 := by dsimp [oddIso] at h; omega
      have ha_lt : a.1.1 + 1 < n + 2 := by have := b.1.2; omega
      let w : Fin (n + 2) := ⟨a.1.1 + 1, ha_lt⟩
      refine ⟨fun heq ↦ by rw [heq] at hab_val; omega, w, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩; change a.1.1 + 1 = 2 * r + 1 at hr; omega
      · rw [pathGraph_adj]; left; rfl
      · rw [pathGraph_adj]; right; dsimp [w]; omega
    · have hba_val : b.1.1 + 2 = a.1.1 := by dsimp [oddIso] at h; omega
      have hb_lt : b.1.1 + 1 < n + 2 := by have := a.1.2; omega
      let w : Fin (n + 2) := ⟨b.1.1 + 1, hb_lt⟩
      refine ⟨fun heq ↦ by rw [heq] at hba_val; omega, w, ?_, ?_, ?_⟩
      · rintro ⟨r, hr⟩; change b.1.1 + 1 = 2 * r + 1 at hr; omega
      · rw [pathGraph_adj]; right; dsimp [w]; omega
      · rw [pathGraph_adj]; left; rfl
  · rintro ⟨hne, w, _, haw, hbw⟩
    rw [pathGraph_adj] at haw hbw
    have hne_val : a.1.1 ≠ b.1.1 := fun h ↦ hne (Subtype.ext (Fin.ext h))
    dsimp [oddIso]
    rcases haw with haw | haw <;> rcases hbw with hbw | hbw <;> omega

private lemma commonNeighborCount_pathGraph_aux (n : ℕ) (B W : Set (Fin (n + 2)))
    (hBW_cover : ∀ x : Fin (n + 2), x ∈ B ∨ x ∈ W)
    {e : Sym2 B} (he : e ∈ (auxGraph (pathGraph (n + 2)) B).edgeSet) :
    commonNeighborCount (pathGraph (n + 2)) B W e = 1 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, auxGraph_adj] at he
    rcases he with ⟨huv, w₀, hw₀B, huw₀, hvw₀⟩
    have hw₀W : w₀ ∈ W := (hBW_cover w₀).resolve_left hw₀B
    have huv_ne : u.1.1 ≠ v.1.1 := fun h ↦ huv (Subtype.ext (Fin.ext h))
    rw [pathGraph_adj] at huw₀ hvw₀
    have hw₀_mid : (u.1.1 + 1 = w₀.1 ∧ w₀.1 + 1 = v.1.1) ∨
        (v.1.1 + 1 = w₀.1 ∧ w₀.1 + 1 = u.1.1) := by
      rcases huw₀ with h1 | h1 <;> rcases hvw₀ with h2 | h2 <;> omega
    have huniq : ∀ w : W, (∀ b : B, (pathGraph (n + 2)).Adj b.1 w.1 ↔ b = u ∨ b = v) →
        w = ⟨w₀, hw₀W⟩ := by
      intro w hw
      have hwu : (pathGraph (n + 2)).Adj u.1 w.1 := (hw u).mpr (Or.inl rfl)
      have hwv : (pathGraph (n + 2)).Adj v.1 w.1 := (hw v).mpr (Or.inr rfl)
      rw [pathGraph_adj] at hwu hwv
      apply Subtype.ext; apply Fin.ext
      change w.1.1 = w₀.1
      rcases hw₀_mid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hwu with hwu | hwu <;> rcases hwv with hwv | hwv <;> omega
    have hmem : ∀ b : B, (pathGraph (n + 2)).Adj b.1 w₀ ↔ b = u ∨ b = v := by
      intro b
      refine ⟨fun hb ↦ ?_, fun h ↦ ?_⟩
      · rw [pathGraph_adj] at hb
        rcases hw₀_mid with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb with hb | hb
        · left; exact Subtype.ext (Fin.ext (by omega))
        · right; exact Subtype.ext (Fin.ext (by omega))
        · right; exact Subtype.ext (Fin.ext (by omega))
        · left; exact Subtype.ext (Fin.ext (by omega))
      · rcases h with rfl | rfl
        · rw [pathGraph_adj]; exact huw₀
        · rw [pathGraph_adj]; exact hvw₀
    rw [commonNeighborCount_mk, Nat.card_eq_one_iff_exists]
    exact ⟨⟨⟨w₀, hw₀W⟩, hmem⟩, fun x ↦ Subtype.ext (huniq x.1 x.2)⟩

private lemma decimatedQuotient_pathGraph_eq {n : ℕ}
    (B W : Set (Fin (n + 2))) [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : (pathGraph (n + 2)).IsBipartiteWith B W)
    (b₀ : B) {m : ℕ} (φ : auxGraph (pathGraph (n + 2)) B ≃g pathGraph (m + 1)) :
    decimatedQuotientExpectedRange (pathGraph (n + 2)) B W b₀ =
      binomialExpectedWalkRange m (1 / 2) := by
  classical
  have hG : (pathGraph (n + 2)).Connected := connected_pathGraph_add_one (n + 1)
  have hcard : 2 ≤ Fintype.card (Fin (n + 2)) := by simp
  let S := auxGraph (pathGraph (n + 2)) B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  have hTree : S.IsTree := by
    rw [φ.isTree_iff]
    exact isTree_pathGraph_add_one m
  have hBip : (bipartiteAuxGraph (pathGraph (n + 2)) B).IsBipartite := hTree.isBipartite
  let lam := bipartiteAuxEdgeLambda (pathGraph (n + 2)) B W
  have hBW_cover : ∀ x : Fin (n + 2), x ∈ B ∨ x ∈ W :=
    mem_left_or_right_of_isBipartiteWith hG hBW hcard
  have hlam : ∀ e ∈ S.edgeFinset, lam e = 2 := fun e he ↦ by
    dsimp only [lam, bipartiteAuxEdgeLambda_def]
    rw [commonNeighborCount_pathGraph_aux n B W hBW_cover (SimpleGraph.mem_edgeFinset.mp he),
      pow_one]
  have hfin_eq : (bipartiteAuxGraph (pathGraph (n + 2)) B).edgeFinset = S.edgeFinset := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset]
    rfl
  have hfac : ∀ g ∈ lazyHeights S b₀,
      (2 : ℝ) ^ constNeighborCount (pathGraph (n + 2)) W g =
        (2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W * treeEdgeProdWeight S lam g := by
    intro g hg
    have h2pow := two_pow_constNeighborCount_eq (pathGraph (n + 2)) B W hBW hBip g
      ((mem_lazyHeights_iff hS).mp hg).2
    have htree : treeEdgeProdWeight S lam g =
        ∏ e ∈ (bipartiteAuxGraph (pathGraph (n + 2)) B).edgeFinset,
          edgeWeightOnPair lam g e := by
      rw [treeEdgeProdWeight_eq_prod_edgeWeightOnPair S lam hg, hfin_eq]
    rw [h2pow, htree]
  have hquot_val : ∀ g : B → ℤ,
      expectedStandardRange
          (quotientGraph (auxGraph (pathGraph (n + 2)) B)
            (zeroEdgeSet (auxGraph (pathGraph (n + 2)) B) g)) =
        walkExpectedRange (componentCount (zeroEdgeSet S g) - 1) := by
    intro g
    obtain ⟨ψ⟩ := quotientGraph_pathGraph_iso hS φ (zeroEdgeSet_subset S g)
    have hpos : 0 < componentCount (zeroEdgeSet S g) := by
      have : Nonempty B := ⟨b₀⟩
      exact componentCount_pos _
    have hcard_c : componentCount (zeroEdgeSet S g) =
        (componentCount (zeroEdgeSet S g) - 1) + 1 := by omega
    rw [Iso.expectedStandardRange_eq (quotientGraph_connected hS _) ψ]
    change expectedStandardRange (pathGraph (componentCount (zeroEdgeSet S g))) = _
    rw [hcard_c, expectedStandardRange_pathGraph, Nat.add_sub_cancel]
  rw [decimatedQuotientExpectedRange_def]
  simp only [hquot_val]
  have hpos2 : (2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W ≠ 0 := by positivity
  have hnum : (∑ g ∈ lazyHeights S b₀,
      (2 : ℝ) ^ constNeighborCount (pathGraph (n + 2)) W g *
        walkExpectedRange (componentCount (zeroEdgeSet S g) - 1)) =
      (2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [hfac g hg, mul_assoc]
  have hden : (∑ g ∈ lazyHeights S b₀,
      (2 : ℝ) ^ constNeighborCount (pathGraph (n + 2)) W g) =
      (2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W *
        ∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ hfac g hg
  change (∑ g ∈ lazyHeights S b₀, (2 : ℝ) ^ constNeighborCount (pathGraph (n + 2)) W g)⁻¹ *
      (∑ g ∈ lazyHeights S b₀, (2 : ℝ) ^ constNeighborCount (pathGraph (n + 2)) W g *
        walkExpectedRange (componentCount (zeroEdgeSet S g) - 1)) = _
  rw [hden, hnum, mul_inv]
  have hcancel : ((2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W)⁻¹ *
      (∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g)⁻¹ *
      ((2 : ℝ) ^ singleNeighborCount (pathGraph (n + 2)) B W *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1)) =
      (∑ g ∈ lazyHeights S b₀, treeEdgeProdWeight S lam g)⁻¹ *
        ∑ g ∈ lazyHeights S b₀,
          treeEdgeProdWeight S lam g *
            walkExpectedRange (componentCount (zeroEdgeSet S g) - 1) := by
    field_simp
  rw [hcancel, weighted_tree_expectation_eq_half hTree b₀ lam hlam walkExpectedRange,
    binomialExpectedWalkRange_def]
  have hcardB : Fintype.card B = m + 1 := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  rw [hcardB]
  simp_rw [show m + 1 - 1 = m by omega]

/-- Path decimation identity (`\label{eq:path-decimation}`): for every `n : ℕ`,
`walkExpectedRange (n + 1) = 1 + t_{n / 2} + t_{(n + 1) / 2}` where
`t_j = binomialExpectedWalkRange j (1 / 2)`. -/
theorem walkExpectedRange_path_decimation (n : ℕ) :
    walkExpectedRange (n + 1) =
      1 + binomialExpectedWalkRange (n / 2) (1 / 2) +
        binomialExpectedWalkRange ((n + 1) / 2) (1 / 2) := by
  classical
  have hG : (pathGraph (n + 2)).Connected := connected_pathGraph_add_one (n + 1)
  have hBW := pathGraph_isBipartiteWith n
  have hcard : 2 ≤ Fintype.card (Fin (n + 2)) := by simp
  let b₀ : evenVerts n := ⟨0, ⟨0, rfl⟩⟩
  let w₀ : oddVerts n := ⟨⟨1, by omega⟩, ⟨0, rfl⟩⟩
  have hdec := expectedStandardRange_eq_one_add_decimation hG hBW hcard b₀ w₀
  have hlhs : expectedStandardRange (pathGraph (n + 2)) = walkExpectedRange (n + 1) :=
    expectedStandardRange_pathGraph (n + 1)
  rw [hlhs] at hdec
  obtain ⟨φ_even⟩ := auxGraph_pathGraph_even_iso n
  obtain ⟨φ_odd⟩ := auxGraph_pathGraph_odd_iso n
  have h1 := decimatedQuotient_pathGraph_eq (evenVerts n) (oddVerts n) hBW b₀ φ_even
  have h2 := decimatedQuotient_pathGraph_eq (oddVerts n) (evenVerts n) hBW.symm w₀ φ_odd
  rw [hdec, h1, h2]
  ring

end PathDecimation

/-! ### 4. Proof of Theorem `thm:bhm` -/

section MainBhmTheorem

universe u

private lemma decimatedQuotientExpectedRange_le_of_ih {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    (ih : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
      Fintype.card U < Fintype.card V → H.Connected → H.IsBipartite →
      expectedStandardRange H ≤ expectedStandardRange (pathGraph (Fintype.card U))) :
    decimatedQuotientExpectedRange G B W b₀ ≤
      binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) := by
  classical
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  have hquot_le : ∀ g ∈ lazyHeights S b₀,
      expectedStandardRange (quotientGraph S (zeroEdgeSet S g)) ≤
        walkExpectedRange ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
    intro g hg
    have hlt := card_quotientGraph_auxGraph_lt hG hBW hcard g
    have hconnQ := quotientGraph_connected hS (zeroEdgeSet S g)
    have hbipQ := quotientGraph_isBipartite_of_zeroEdgeSet hS ⟨g, hg, rfl⟩
    let Q := quotientGraph S (zeroEdgeSet S g)
    let C := (edgeSubgraph (zeroEdgeSet S g)).ConnectedComponent
    have hih := ih Q hlt hconnQ hbipQ
    have hcard_eq : Fintype.card C =
        ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) + 1 := by
      have h1 : componentCount (zeroEdgeSet S g) = Fintype.card C :=
        componentCount_def (zeroEdgeSet S g)
      have h2 : edgeRank B (zeroEdgeSet S g) = Fintype.card B - Fintype.card C := by
        change Fintype.card B -
          Nat.card (edgeSubgraph (zeroEdgeSet S g)).ConnectedComponent = _
        rw [← componentCount_eq_natCard, h1]
      have h3 : 0 < Fintype.card C := by
        have : Nonempty C := ⟨(edgeSubgraph (zeroEdgeSet S g)).connectedComponentMk b₀⟩
        exact Fintype.card_pos
      have h4 : Fintype.card C ≤ Fintype.card B := by
        rw [← h1]
        exact componentCount_le_card (zeroEdgeSet S g)
      omega
    have hpath_eq : expectedStandardRange (pathGraph (Fintype.card C)) =
        walkExpectedRange ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
      rw [hcard_eq, expectedStandardRange_pathGraph]
    exact hih.trans_eq hpath_eq
  have hsum_le : decimatedQuotientExpectedRange G B W b₀ ≤
      ∑ A ∈ S.edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A) := by
    let Z := ∑ g ∈ lazyHeights S b₀, (2 : ℝ) ^ constNeighborCount G W g
    have hZ_pos : 0 < Z := by
      dsimp only [Z]
      exact Finset.sum_pos (fun _ _ ↦ pow_pos (by norm_num) _) (lazyHeights_nonempty hS b₀)
    have hdec_le : decimatedQuotientExpectedRange G B W b₀ ≤
        Z⁻¹ * ∑ g ∈ lazyHeights S b₀,
          (2 : ℝ) ^ constNeighborCount G W g *
            walkExpectedRange ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
      rw [decimatedQuotientExpectedRange_def]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg ↦ ?_) (inv_nonneg.mpr hZ_pos.le)
      exact mul_le_mul_of_nonneg_left (hquot_le g hg) (pow_nonneg (by norm_num) _)
    have hrhs_eq : (∑ A ∈ S.edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal *
          walkExpectedRange ((Fintype.card B - 1) - edgeRank B A)) =
        Z⁻¹ * ∑ g ∈ lazyHeights S b₀,
          (2 : ℝ) ^ constNeighborCount G W g *
            walkExpectedRange ((Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g)) := by
      have hcomp := auxZeroSetPMF_sum_eq_weighted_avg G hG hBW hcard b₀ walkExpectedRange
      have hrank_eq : ∀ g : B → ℤ,
          (Fintype.card B - 1) - edgeRank B (zeroEdgeSet S g) =
            componentCount (zeroEdgeSet S g) - 1 := fun g ↦ by
        have : Nonempty B := hS.nonempty
        have hle := componentCount_le_card (zeroEdgeSet S g)
        have hpos := componentCount_pos (zeroEdgeSet S g)
        change (Fintype.card B - 1) - (Fintype.card B - componentCount (zeroEdgeSet S g)) =
          componentCount (zeroEdgeSet S g) - 1
        omega
      simp_rw [hrank_eq]
      exact hcomp
    rwa [hrhs_eq]
  exact hsum_le.trans (single_class_comparison G hG hBW hcard b₀)

private lemma expectedStandardRange_pathGraph_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    expectedStandardRange (pathGraph n) = walkExpectedRange (n - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  subst hk
  exact expectedStandardRange_pathGraph k

private lemma bhm_expectation_aux :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → G.IsBipartite →
      expectedStandardRange G ≤ expectedStandardRange (pathGraph n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG hbip
    classical
    by_cases hn1 : n ≤ 1
    · rw [expectedStandardRange_of_card_le_one G (hcard ▸ hn1),
        expectedStandardRange_of_card_le_one (pathGraph n) (by simp [hn1])]
    · have hcard2 : 2 ≤ Fintype.card V := by omega
      obtain ⟨B, W, hBW⟩ := hbip.exists_isBipartiteWith
      let _ : Fintype B := Fintype.ofFinite B
      let _ : DecidableEq B := Classical.decEq B
      let _ : Fintype W := Fintype.ofFinite W
      let _ : DecidableEq W := Classical.decEq W
      obtain ⟨b₀⟩ := nonempty_left_of_isBipartiteWith hG hBW hcard2
      obtain ⟨w₀⟩ := nonempty_right_of_isBipartiteWith hG hBW hcard2
      have hih_same : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
          Fintype.card U < Fintype.card V → H.Connected → H.IsBipartite →
          expectedStandardRange H ≤ expectedStandardRange (pathGraph (Fintype.card U)) := by
        intro U _ H hlt hHconn hHbip
        exact ih (Fintype.card U) (hcard ▸ hlt) H rfl hHconn hHbip
      have hdec := expectedStandardRange_eq_one_add_decimation hG hBW hcard2 b₀ w₀
      have hB := decimatedQuotientExpectedRange_le_of_ih G hG hBW hcard2 b₀ hih_same
      have hW := decimatedQuotientExpectedRange_le_of_ih G hG hBW.symm hcard2 w₀ hih_same
      have hpart_le : expectedStandardRange G ≤
          1 + binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) +
            binomialExpectedWalkRange (Fintype.card W - 1) (1 / 2) := by
        linarith
      have hsum_BW : Fintype.card B + Fintype.card W = n := by
        have hU : B.toFinset ∪ W.toFinset = Finset.univ := by
          ext x
          simpa using (mem_left_or_right_of_isBipartiteWith hG hBW hcard2 x)
        have hD : Disjoint B.toFinset W.toFinset := by
          rw [Finset.disjoint_left]
          intro x hxB hxW
          exact Set.disjoint_left.mp hBW.disjoint (Set.mem_toFinset.mp hxB)
            (Set.mem_toFinset.mp hxW)
        have hcu := Finset.card_union_of_disjoint hD
        rw [hU, Finset.card_univ, Set.toFinset_card, Set.toFinset_card, hcard] at hcu
        exact hcu.symm
      have hB_pos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨b₀⟩
      have hW_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
      have hbal := binomialHalf_balance (Fintype.card B - 1) (Fintype.card W - 1)
      have hn_sub : (Fintype.card B - 1) + (Fintype.card W - 1) = n - 2 := by omega
      have hpath_dec := walkExpectedRange_path_decimation (n - 2)
      have hn_eq : n - 2 + 1 = n - 1 := by omega
      rw [hn_sub, hn_eq] at hbal
      rw [hn_eq] at hpath_dec
      have hpath_id := expectedStandardRange_pathGraph_eq_of_two_le (by omega : 2 ≤ n)
      linarith

/-- Bipartition-size refinement (`\label{eq:partition-bound}`): for every finite connected
bipartite simple graph `G` on at least two vertices with bipartition `(B, W)`,
`expectedStandardRange G ≤ 1 + t_{|B|-1} + t_{|W|-1}`. -/
theorem bhm_expectation_partition_bound {V : Type u} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) :
    expectedStandardRange G ≤
      1 + binomialExpectedWalkRange (Fintype.card B - 1) (1 / 2) +
        binomialExpectedWalkRange (Fintype.card W - 1) (1 / 2) := by
  classical
  obtain ⟨b₀⟩ := nonempty_left_of_isBipartiteWith hG hBW hcard
  obtain ⟨w₀⟩ := nonempty_right_of_isBipartiteWith hG hBW hcard
  have hdec := expectedStandardRange_eq_one_add_decimation hG hBW hcard b₀ w₀
  have hih : ∀ {U : Type u} [Fintype U] (H : SimpleGraph U),
      Fintype.card U < Fintype.card V → H.Connected → H.IsBipartite →
      expectedStandardRange H ≤ expectedStandardRange (pathGraph (Fintype.card U)) := by
    intro U _ H _ hHconn hHbip
    exact bhm_expectation_aux.{u} (Fintype.card U) H rfl hHconn hHbip
  have hB := decimatedQuotientExpectedRange_le_of_ih G hG hBW hcard b₀ hih
  have hW := decimatedQuotientExpectedRange_le_of_ih G hG hBW.symm hcard w₀ hih
  linarith

/-- BHM expectation theorem (`\label{thm:bhm}`, `\label{eq:bhm}`): every finite connected
bipartite simple graph `G` on `n` vertices satisfies `expectedStandardRange G ≤
expectedStandardRange (pathGraph n)`. -/
theorem bhm_expectation_inequality {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hbip : G.IsBipartite) :
    expectedStandardRange G ≤ expectedStandardRange (pathGraph (Fintype.card V)) :=
  bhm_expectation_aux.{u} (Fintype.card V) G rfl hG hbip

end MainBhmTheorem

end Papers.arxiv_2609_19728

end
