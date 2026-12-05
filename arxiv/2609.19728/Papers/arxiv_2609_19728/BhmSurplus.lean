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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2609_19728.Decimation
public import Papers.arxiv_2609_19728.FourierBoundary
public import Papers.arxiv_2609_19728.GraphContraction
public import Papers.arxiv_2609_19728.HeightFunctions
public import Papers.arxiv_2609_19728.PathEnvelope

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Weighted Zero-Set Marginal Law and Rank Surplus in Cyclic Auxiliary Graphs

This module formalizes Section 4.2 (`\label{prop:bhm-surplus}`) of Yinfeng Zhu,
"Paths maximize the expected range of graph-indexed random walks" (`arXiv:2609.19728`):

1. **Weighted zero-set marginal PMF**: `auxZeroSetPMF` pushes forward the
   `2 ^ constNeighborCount G W g`-weighted lazy height measure `weightedLazyPMF` on `auxGraph G B`
   along `zeroEdgeSet (auxGraph G B)` to a `PMF (Finset (Sym2 B))` supported on subsets of
   `(auxGraph G B).edgeFinset`. Using `marginal_decimateHeight_eq` and
   `pow_two_mul_card_forest_subset_zeroEdgeSet`, it satisfies the forest inequality
   `\mathbb{P}(F \subseteq A) \ge 2^{-|F|}` (`auxZeroSetPMF_forest_bound`) and single-edge
   bound `\mathbb{P}(e \in A) \ge 1/2` (`auxZeroSetPMF_edge_prob`).
2. **Odd-cycle rank surplus**: when `auxGraph G B` is not bipartite, it contains an odd cycle `C`
   of length `\ell \ge 3`, on which `Z_C = |A \cap E(C)|` is positive and odd, giving the
   pointwise rank certificate `(\ell - 1) q_C \ge (\ell - 2) Z_C + 1` and
   `\mathbb{E}[q_C] \ge (\ell - 1)/2 + 1/(2(\ell - 1))`.
3. **Even-cycle rank surplus via Fourier boundary inequality**: when `auxGraph G B` is bipartite
   and contains a cycle, it contains an even cycle `C` of length `\ell \ge 4`. Deleting `E(C)`
   leaves a graph `H` every component of which meets `V(C)`. Applying `boundaryPartition_le_zero`
   compares the no-zero-edge event `P_*` against the all-zero-edge event `P_0` to yield
   `P_* \le P_0 / 2`, which combined with parity gives
   `\mathbb{E}[q_C] \ge (\ell - 1)/2 + 1/(2(\ell - 3))`.
4. **Global rank surplus (`\label{prop:bhm-surplus}`)**: extending `C` to a spanning tree of
   `auxGraph G B` via `exists_extend_local_forest` yields `d = |B| - 1 \ge 2` and
   `\mathbb{E}[\mathrm{rk}(A)] \ge d/2 + 1/(2d)` (`bhm_rank_surplus`).

## Main declarations

* `Papers.«arxiv-2609.19728».auxZeroSetPMF`: weighted marginal PMF of full zero sets on
  `auxGraph G B`.
* `Papers.«arxiv-2609.19728».auxZeroSetPMF_support_subset`,
  `Papers.«arxiv-2609.19728».auxZeroSetPMF_eq_of_root`,
  `Papers.«arxiv-2609.19728».auxZeroSetPMF_forest_bound`,
  `Papers.«arxiv-2609.19728».auxZeroSetPMF_edge_prob`: support, root invariance, forest lower
  bound, and edge probability lower bound for `auxZeroSetPMF`.
* `Papers.«arxiv-2609.19728».bhm_rank_surplus`,
  `Papers.«arxiv-2609.19728».bhm_rank_surplus_graphicRank`: rank surplus `d \ge 2` and
  `\mathbb{E}[\mathrm{rk}(A)] \ge d/2 + 1/(2d)` whenever `auxGraph G B` contains a cycle.

## Source correspondence

* `bhm_proof.tex`, Section 4.2 (`\label{prop:bhm-surplus}`,
  `\label{eq:odd-certificate}`, `\label{eq:odd-rank}`, `\label{eq:cycle-events}`,
  `\label{eq:even-certificate}`, `\label{eq:even-rank}`).
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-! ### 1. Weighted Zero-Set Marginal PMF and Forest Bounds -/

section AuxZeroSetPMF

lemma auxZeroSetWeight_sum_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B) :
    0 < ∑ g ∈ lazyHeights (auxGraph G B) b₀,
      auxZeroSetWeight G B W (zeroEdgeSet (auxGraph G B) g) :=
  Finset.sum_pos (fun _ _ ↦ auxZeroSetWeight_pos G B W _)
    (lazyHeights_nonempty (auxGraph_connected hG hBW hcard) b₀)

/-- The weighted marginal probability mass function on `Finset (Sym2 B)` induced by sampling
`g ∈ lazyHeights (auxGraph G B) b₀` with weight `2 ^ constNeighborCount G W g` and taking
`zeroEdgeSet (auxGraph G B) g`. -/
noncomputable def auxZeroSetPMF {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B) :
    PMF (Finset (Sym2 B)) :=
  (weightedLazyPMF b₀ (auxZeroSetWeight G B W)
    (fun A ↦ (auxZeroSetWeight_pos G B W A).le)
    (auxZeroSetWeight_sum_pos G hG hBW hcard b₀)).map (zeroEdgeSet (auxGraph G B))

/-- Definitional characterization of `auxZeroSetPMF`. -/
theorem auxZeroSetPMF_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B) :
    auxZeroSetPMF G hG hBW hcard b₀ =
      (weightedLazyPMF b₀ (auxZeroSetWeight G B W)
        (fun A ↦ (auxZeroSetWeight_pos G B W A).le)
        (auxZeroSetWeight_sum_pos G hG hBW hcard b₀)).map (zeroEdgeSet (auxGraph G B)) :=
  rfl

/-- Every edge set in the support of `auxZeroSetPMF` is contained in `(auxGraph G B).edgeFinset`. -/
theorem auxZeroSetPMF_support_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] :
    ∀ A ∈ (auxZeroSetPMF G hG hBW hcard b₀).support, A ⊆ (auxGraph G B).edgeFinset := by
  intro A hA
  rw [auxZeroSetPMF_def, PMF.mem_support_map_iff] at hA
  obtain ⟨g, _, rfl⟩ := hA
  exact zeroEdgeSet_subset (auxGraph G B) g

private lemma sum_weightedLazyPMF_auxZeroSetWeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B) :
    (∑ g ∈ lazyHeights (auxGraph G B) b₀,
        auxZeroSetWeight G B W (zeroEdgeSet (auxGraph G B) g)) =
      ((standardHeights G b₀.1).card : ℝ) := by
  rw [Finset.sum_congr rfl fun g _ ↦ auxZeroSetWeight_zeroEdgeSet hBW g]
  exact_mod_cast (marginal_decimateHeight_eq hG hBW hcard b₀.1 b₀).1.symm

private lemma auxZeroSetPMF_toReal_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    (A : Finset (Sym2 B)) :
    (auxZeroSetPMF G hG hBW hcard b₀ A).toReal =
      ((standardHeights G b₀.1).card : ℝ)⁻¹ *
        ∑ g ∈ (lazyHeights (auxGraph G B) b₀).filter
            (fun g ↦ zeroEdgeSet (auxGraph G B) g = A),
          (2 : ℝ) ^ constNeighborCount G W g := by
  let S := auxGraph G B
  let hZ := auxZeroSetWeight_sum_pos G hG hBW hcard b₀
  let μ₀ := weightedLazyPMF b₀ (auxZeroSetWeight G B W)
    (fun E ↦ (auxZeroSetWeight_pos G B W E).le) hZ
  have htsum : (auxZeroSetPMF G hG hBW hcard b₀ A) =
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
  rw [htsum, ENNReal.toReal_sum hne_top]
  have hterm : ∀ g ∈ lazyHeights S b₀,
      (if A = zeroEdgeSet S g then μ₀ g else 0).toReal =
        if zeroEdgeSet S g = A then
          ((standardHeights G b₀.1).card : ℝ)⁻¹ * (2 : ℝ) ^ constNeighborCount G W g
        else 0 := fun g hg ↦ by
    by_cases hAg : zeroEdgeSet S g = A
    · rw [ite_eq_left hAg.symm, ite_eq_left hAg]
      have hμ : μ₀ g = ENNReal.ofReal
          (auxZeroSetWeight G B W (zeroEdgeSet S g) /
            ∑ g' ∈ lazyHeights S b₀, auxZeroSetWeight G B W (zeroEdgeSet S g')) := by
        rw [weightedLazyPMF_apply, ite_eq_left hg]
      rw [hμ, ENNReal.toReal_ofReal (div_nonneg (auxZeroSetWeight_pos G B W _).le hZ.le),
        auxZeroSetWeight_zeroEdgeSet hBW g,
        sum_weightedLazyPMF_auxZeroSetWeight_eq G hG hBW hcard b₀, div_eq_inv_mul]
    · have hAg' : A ≠ zeroEdgeSet S g := fun h ↦ hAg h.symm
      rw [ite_eq_right hAg', ite_eq_right hAg, ENNReal.toReal_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]

private lemma sum_auxZeroSetPMF_mul_eq_lazy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (Φ : Finset (Sym2 B) → ℝ) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * Φ A) =
      ((standardHeights G b₀.1).card : ℝ)⁻¹ *
        ∑ g ∈ lazyHeights (auxGraph G B) b₀,
          (2 : ℝ) ^ constNeighborCount G W g * Φ (zeroEdgeSet (auxGraph G B) g) := by
  let S := auxGraph G B
  have hcongr : (∑ A ∈ S.edgeFinset.powerset,
      (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * Φ A) =
      ((standardHeights G b₀.1).card : ℝ)⁻¹ *
        ∑ A ∈ S.edgeFinset.powerset,
          ∑ g ∈ (lazyHeights S b₀).filter (fun g ↦ zeroEdgeSet S g = A),
            (2 : ℝ) ^ constNeighborCount G W g * Φ (zeroEdgeSet S g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [auxZeroSetPMF_toReal_eq G hG hBW hcard b₀ A, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (s := lazyHeights S b₀)
    (t := S.edgeFinset.powerset) (g := zeroEdgeSet S)
    (fun g _ ↦ Finset.mem_powerset.mpr (zeroEdgeSet_subset S g))]

private lemma sum_auxZeroSetPMF_mul_eq_standard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (Φ : Finset (Sym2 B) → ℝ) :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * Φ A) =
      ((standardHeights G b₀.1).card : ℝ)⁻¹ *
        ∑ f ∈ standardHeights G b₀.1,
          Φ (zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f)) := by
  rw [sum_auxZeroSetPMF_mul_eq_lazy G hG hBW hcard b₀ Φ]
  congr 1
  have hm := (marginal_decimateHeight_eq hG hBW hcard b₀.1 b₀).2
  have hfib : (∑ g ∈ lazyHeights (auxGraph G B) b₀,
      (2 : ℝ) ^ constNeighborCount G W g * Φ (zeroEdgeSet (auxGraph G B) g)) =
      ∑ g ∈ lazyHeights (auxGraph G B) b₀,
        ∑ f ∈ (standardHeights G b₀.1).filter (fun f ↦ decimateHeight B b₀ f = g),
          Φ (zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f)) := by
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hcardg : ((2 : ℝ) ^ constNeighborCount G W g) =
        (((standardHeights G b₀.1).filter (fun f ↦ decimateHeight B b₀ f = g)).card : ℝ) := by
      exact_mod_cast (hm g hg).symm
    rw [hcardg, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
  rw [hfib]
  exact Finset.sum_fiberwise_of_maps_to (s := standardHeights G b₀.1)
    (t := lazyHeights (auxGraph G B) b₀) (g := decimateHeight B b₀)
    (fun f hf ↦ decimateHeight_mem_lazyHeights hG hBW hcard b₀.1 b₀ hf)
    (fun f ↦ Φ (zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f)))

/-- `auxZeroSetPMF` is independent of the choice of root `b₀ : B`. -/
theorem auxZeroSetPMF_eq_of_root {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ b₀' : B) :
    auxZeroSetPMF G hG hBW hcard b₀ = auxZeroSetPMF G hG hBW hcard b₀' := by
  classical
  refine PMF.ext fun A ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff'
    (PMF.apply_ne_top (auxZeroSetPMF G hG hBW hcard b₀) A)
    (PMF.apply_ne_top (auxZeroSetPMF G hG hBW hcard b₀') A),
    auxZeroSetPMF_toReal_eq G hG hBW hcard b₀ A,
    auxZeroSetPMF_toReal_eq G hG hBW hcard b₀' A]
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  let r := rerootLazyEquiv hS b₀ b₀'
  have hzero_reroot : ∀ g : {g : B → ℤ // g ∈ lazyHeights S b₀},
      zeroEdgeSet S (r g).1 = zeroEdgeSet S g.1 := by
    intro g; ext e
    induction e using Sym2.inductionOn with | _ u v =>
    simp only [mk_mem_zeroEdgeSet_iff, r, rerootLazyEquiv_apply, sub_left_inj]
  have hcard_std : (standardHeights G b₀.1).card = (standardHeights G b₀'.1).card := by
    let rs := rerootStandardEquiv hG b₀.1 b₀'.1
    exact Finset.card_bij (fun f hf ↦ (rs ⟨f, hf⟩).1) (fun f hf ↦ (rs ⟨f, hf⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (rs.injective (Subtype.ext h)))
      (fun f' hf' ↦ ⟨(rs.symm ⟨f', hf'⟩).1, (rs.symm ⟨f', hf'⟩).2,
        congrArg Subtype.val (rs.apply_symm_apply ⟨f', hf'⟩)⟩)
  have hsum_eq :
      (∑ g ∈ (lazyHeights S b₀).filter (fun g ↦ zeroEdgeSet S g = A),
          (2 : ℝ) ^ constNeighborCount G W g) =
        ∑ g' ∈ (lazyHeights S b₀').filter (fun g' ↦ zeroEdgeSet S g' = A),
          (2 : ℝ) ^ constNeighborCount G W g' := by
    refine Finset.sum_bij (fun g hg ↦ (r ⟨g, (Finset.mem_filter.mp hg).1⟩).1)
      (fun g hg ↦ Finset.mem_filter.mpr
        ⟨(r ⟨g, (Finset.mem_filter.mp hg).1⟩).2,
          (hzero_reroot ⟨g, (Finset.mem_filter.mp hg).1⟩).trans
            (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (r.injective (Subtype.ext h)))
      (fun g' hg' ↦ ⟨(r.symm ⟨g', (Finset.mem_filter.mp hg').1⟩).1,
        Finset.mem_filter.mpr
          ⟨(r.symm ⟨g', (Finset.mem_filter.mp hg').1⟩).2, by
            have hz := (hzero_reroot (r.symm ⟨g', (Finset.mem_filter.mp hg').1⟩)).symm
            rw [r.apply_symm_apply] at hz
            exact hz.trans (Finset.mem_filter.mp hg').2⟩,
        congrArg Subtype.val (r.apply_symm_apply ⟨g', (Finset.mem_filter.mp hg').1⟩)⟩)
      (fun g hg ↦ by
        rw [constNeighborCount_eq_of_zeroEdgeSet_eq hBW
          (hzero_reroot ⟨g, (Finset.mem_filter.mp hg).1⟩)])
  rw [hcard_std, hsum_eq]

/-- Forest lower bound for `auxZeroSetPMF`: for every forest `F ⊆ (auxGraph G B).edgeFinset`,
`\mathbb{P}(F \subseteq A) \ge 2^{-|F|}`. -/
theorem auxZeroSetPMF_forest_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] {F : Finset (Sym2 B)}
    (hFG : F ⊆ (auxGraph G B).edgeFinset)
    (hF : (SimpleGraph.fromEdgeSet (F : Set (Sym2 B))).IsAcyclic) :
    (1 / 2 : ℝ) ^ F.card ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset.filter (fun A ↦ F ⊆ A),
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal := by
  classical
  let S := auxGraph G B
  have hsum := sum_auxZeroSetPMF_mul_eq_standard G hG hBW hcard b₀
    (fun A ↦ if F ⊆ A then (1 : ℝ) else 0)
  have hLHS : (∑ A ∈ S.edgeFinset.powerset,
      (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * if F ⊆ A then (1 : ℝ) else 0) =
      ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ F ⊆ A),
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal := by
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hRHS : (∑ f ∈ standardHeights G b₀.1,
      if F ⊆ zeroEdgeSet S (decimateHeight B b₀ f) then (1 : ℝ) else 0) =
      (((standardHeights G b₀.1).filter
        (fun f ↦ F ⊆ zeroEdgeSet S (decimateHeight B b₀ f))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hLHS, hRHS] at hsum
  rw [hsum]
  have hbound : ((standardHeights G b₀.1).card : ℝ) ≤
      (((standardHeights G b₀.1).filter
        (fun f ↦ F ⊆ zeroEdgeSet S (decimateHeight B b₀ f))).card : ℝ) *
      (2 : ℝ) ^ F.card := by
    rw [mul_comm]
    exact_mod_cast pow_two_mul_card_forest_subset_zeroEdgeSet hG hBW hcard b₀.1 b₀ hFG hF
  have hpos : (0 : ℝ) < ((standardHeights G b₀.1).card : ℝ) := by
    have hne : (standardHeights G b₀.1).Nonempty :=
      (standardHeights_nonempty_iff hG b₀.1).mpr hBW.isBipartite
    exact Nat.cast_pos.mpr hne.card_pos
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ hpow_pos, mul_assoc]
  exact (le_inv_mul_iff₀ hpos).mpr (by simpa using hbound)

private lemma isAcyclic_edgeSubgraph_singleton {V : Type*} (e : Sym2 V) :
    (edgeSubgraph ({e} : Finset (Sym2 V))).IsAcyclic := by
  classical
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
  have hsub : c.edges.toFinset ⊆ ({e} : Finset (Sym2 V)) := by
    intro e' he'
    rw [List.mem_toFinset] at he'
    induction e' using Sym2.inductionOn with | _ x y =>
    have hadj : (edgeSubgraph ({e} : Finset (Sym2 V))).Adj x y := c.adj_of_mem_edges he'
    rw [edgeSubgraph_adj] at hadj
    exact hadj.1
  have hcard1 : c.edges.toFinset.card ≤ 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_singleton e).le
  have hcard2 : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hnodup, Walk.length_edges]
  omega

/-- Single-edge lower bound for `auxZeroSetPMF`: every edge `e ∈ (auxGraph G B).edgeFinset` is
zero with probability at least `1 / 2`. -/
theorem auxZeroSetPMF_edge_prob {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] {e : Sym2 B}
    (he : e ∈ (auxGraph G B).edgeFinset) :
    (1 / 2 : ℝ) ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset.filter (fun A ↦ e ∈ A),
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal := by
  have hfb := auxZeroSetPMF_forest_bound G hG hBW hcard b₀ (F := {e})
    (Finset.singleton_subset_iff.mpr he) (isAcyclic_edgeSubgraph_singleton e)
  simpa using hfb

private lemma sum_auxZeroSetPMF_inter_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] {E' : Finset (Sym2 B)}
    (hE' : E' ⊆ (auxGraph G B).edgeFinset) :
    (E'.card : ℝ) / 2 ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * ((A ∩ E').card : ℝ) := by
  classical
  let S := auxGraph G B
  let μ := auxZeroSetPMF G hG hBW hcard b₀
  have hcard_eq : ∀ A : Finset (Sym2 B),
      ((A ∩ E').card : ℝ) = ∑ e ∈ E', if e ∈ A then (1 : ℝ) else 0 := fun A ↦ by
    rw [show A ∩ E' = E'.filter (fun e ↦ e ∈ A) from by ext e; simp [and_comm],
      Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcard_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : (∑ _e ∈ E', (1 / 2 : ℝ)) ≤
      ∑ e ∈ E', ∑ A ∈ S.edgeFinset.powerset,
        (μ A).toReal * (if e ∈ A then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    have hprob := auxZeroSetPMF_edge_prob G hG hBW hcard b₀ (hE' he)
    have hfilt : (∑ A ∈ S.edgeFinset.powerset,
        (μ A).toReal * (if e ∈ A then (1 : ℝ) else 0)) =
        ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ e ∈ A), (μ A).toReal := by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hfilt]
    exact hprob
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div] at hterm
  exact hterm

end AuxZeroSetPMF

/-! ### 2. Cycle Extraction, Path Acyclicity, Cycle Rank, and Walk Parity -/

section CycleHelpers

private lemma exists_closed_subwalk_of_not_isPath {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), ¬ p.IsPath →
      ∃ (x : V) (p₁ : G.Walk u x) (c₀ : G.Walk x x) (p₂ : G.Walk x v),
        p = p₁.append (c₀.append p₂) ∧ 0 < c₀.length
  | _, _, .nil, hp => False.elim (hp Walk.IsPath.nil)
  | u, v, .cons (v := w) hadj q, hp => by
    classical
    rw [Walk.cons_isPath_iff, not_and, not_not] at hp
    by_cases hq : q.IsPath
    · have hu : u ∈ q.support := hp hq
      refine ⟨u, .nil, .cons hadj (q.takeUntil u hu), q.dropUntil u hu, ?_, ?_⟩
      · rw [Walk.nil_append, Walk.cons_append, Walk.take_spec]
      · rw [Walk.length_cons]
        exact Nat.succ_pos _
    · obtain ⟨x, q₁, c₀, q₂, hqeq, hlen⟩ := exists_closed_subwalk_of_not_isPath q hq
      refine ⟨x, .cons hadj q₁, c₀, q₂, ?_, hlen⟩
      rw [hqeq, Walk.cons_append]

private lemma exists_odd_isCycle_of_odd_closed_walk {V : Type*} {G : SimpleGraph V} :
    ∀ (n : ℕ) {u : V} (w : G.Walk u u), w.length = n → Odd w.length →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u w hn hodd
    by_cases hc : w.IsCycle
    · exact ⟨u, w, hc, hodd⟩
    · have hlen3 : 3 ≤ w.length := by
        by_contra hlt
        rcases (by omega : w.length = 0 ∨ w.length = 1 ∨ w.length = 2) with h0 | h1 | h2
        · rw [h0] at hodd; exact (by decide : ¬ Odd 0) hodd
        · cases w with
          | nil => simp at h1
          | cons hadj q =>
            cases q with
            | nil => exact G.loopless.irrefl _ hadj
            | cons _ _ => simp at h1
        · rw [h2] at hodd; exact (by decide : ¬ Odd 2) hodd
      cases w with
      | nil => simp at hlen3
      | @cons _ v _ hadj p =>
        have hptail : ¬ p.IsPath := by
          intro hp
          have htail : (Walk.cons hadj p).tail.IsPath := by simpa using hp
          exact hc ((Walk.isCycle_iff_isPath_tail_and_le_length).mpr ⟨htail, hlen3⟩)
        obtain ⟨x, p₁, c₀, p₂, hpeq, hc₀_pos⟩ := exists_closed_subwalk_of_not_isPath p hptail
        let w' : G.Walk u u := (Walk.cons hadj p₁).append p₂
        have hlen_sum : (Walk.cons hadj p).length = w'.length + c₀.length := by
          have hp_len : p.length = p₁.length + (c₀.length + p₂.length) := by
            rw [hpeq, Walk.length_append, Walk.length_append]
          rw [Walk.length_cons, hp_len, Walk.length_append, Walk.length_cons]
          omega
        have hw'_pos : 0 < w'.length := by rw [Walk.length_append, Walk.length_cons]; omega
        have hw'_lt : w'.length < n := by omega
        have hc₀_lt : c₀.length < n := by omega
        rw [hlen_sum, Nat.odd_add] at hodd
        by_cases hw'_odd : Odd w'.length
        · exact ih w'.length hw'_lt w' rfl hw'_odd
        · exact ih c₀.length hc₀_lt c₀ rfl
            (Nat.not_even_iff_odd.mp fun hev ↦ hw'_odd (hodd.mpr hev))

private lemma exists_odd_isCycle_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : ¬ G.IsBipartite) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  rw [isBipartite_iff_forall_walk_even_length] at hbip
  push Not at hbip
  obtain ⟨u, w, hne⟩ := hbip
  exact exists_odd_isCycle_of_odd_closed_walk w.length w rfl hne

private lemma exists_even_isCycle_of_isBipartite_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hcyc : ¬ G.IsAcyclic) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Even c.length := by
  rw [not_isAcyclic_iff_exists_isCycle] at hcyc
  obtain ⟨v, c, hc⟩ := hcyc
  exact ⟨v, c, hc, isBipartite_iff_forall_walk_even_length.mp hbip v c⟩

private lemma card_subgraphEdgeFinset_cycle {V : Type*} [Fintype V]
    {S : SimpleGraph V} {v₀ : V} {c : S.Walk v₀ v₀} (hc : c.IsCycle) :
    (subgraphEdgeFinset c.toSubgraph).card = c.length := by
  classical
  have heq : subgraphEdgeFinset c.toSubgraph = c.edges.toFinset := by
    ext e
    rw [mem_subgraphEdgeFinset_iff, List.mem_toFinset, c.mem_edges_toSubgraph]
  rw [heq, List.toFinset_card_of_nodup hc.isTrail.edges_nodup, Walk.length_edges]

private lemma subgraphEdgeFinset_cycle_subset {V : Type*} [Fintype V]
    {S : SimpleGraph V} [Fintype S.edgeSet] {v₀ : V} (c : S.Walk v₀ v₀) :
    subgraphEdgeFinset c.toSubgraph ⊆ S.edgeFinset := by
  intro e he
  rw [mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph] at he
  exact SimpleGraph.mem_edgeFinset.mpr (c.edges_subset_edgeSet he)

private lemma card_verts_toSubgraph_cycle {V : Type*}
    {S : SimpleGraph V} {v₀ : V} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    [Fintype c.toSubgraph.verts] :
    Fintype.card c.toSubgraph.verts = c.length := by
  classical
  have hsupp_eq : ∀ x : V, x ∈ c.support ↔ x ∈ c.dropLast.support := fun x ↦ by
    rw [← c.support_dropLast_concat hc.not_nil, List.mem_append, List.mem_singleton]
    exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ c.dropLast.start_mem_support), Or.inl⟩
  have hfin_eq : c.toSubgraph.verts.toFinset = c.dropLast.support.toFinset := by
    ext x
    rw [Set.mem_toFinset, c.mem_verts_toSubgraph, List.mem_toFinset, hsupp_eq]
  rw [← Set.toFinset_card, hfin_eq,
    List.toFinset_card_of_nodup hc.isPath_dropLast.support_nodup,
    Walk.length_support, c.length_dropLast_add_one hc.not_nil]

private lemma length_cycle_le_card {V : Type*} [Fintype V]
    {S : SimpleGraph V} {v₀ : V} {c : S.Walk v₀ v₀} (hc : c.IsCycle) :
    c.length ≤ Fintype.card V := by
  classical
  rw [← card_verts_toSubgraph_cycle hc]
  exact Fintype.card_subtype_le _

private lemma isAcyclic_spanningCoe_toSubgraph_of_isPath {V : Type*} {S : SimpleGraph V} :
    ∀ {u v : V} (p : S.Walk u v), p.IsPath → p.toSubgraph.spanningCoe.IsAcyclic
  | u, _, .nil, _ => by
    have hbot : (Walk.nil : S.Walk u u).toSubgraph.spanningCoe = ⊥ := by
      ext a b; simp [Walk.toSubgraph]
    rw [hbot]; exact isAcyclic_bot
  | u, v, .cons (v := w) hadj q, hp => by
    classical
    rw [Walk.cons_isPath_iff] at hp
    have ih := isAcyclic_spanningCoe_toSubgraph_of_isPath q hp.1
    let G₁ := (Walk.cons hadj q).toSubgraph.spanningCoe
    let G₂ := q.toSubgraph.spanningCoe
    have hadj_G₁ : ∀ a b : V, G₁.Adj a b ↔ s(u, w) = s(a, b) ∨ q.toSubgraph.Adj a b :=
      fun _ _ ↦ Iff.rfl
    have hne_u_of_q : ∀ {a b : V}, q.toSubgraph.Adj a b → a ≠ u := fun hab ha ↦
      hp.2 (ha ▸ q.mem_verts_toSubgraph.mp hab.fst_mem)
    intro x c hc
    by_cases hu : u ∈ c.support
    · let c' := c.rotate u hu
      have hc' : c'.IsCycle := hc.rotate hu
      have huniq_nbr : ∀ y : V, G₁.Adj u y → y = w := by
        intro y huy
        rcases (hadj_G₁ u y).mp huy with hs | hq
        · rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, rfl⟩ | ⟨_, _⟩
          · rfl
          · exact False.elim (hadj.ne (by subst_vars; rfl))
        · exact False.elim (hne_u_of_q hq rfl)
      exact hc'.snd_ne_penultimate
        ((huniq_nbr c'.snd (c'.adj_snd hc'.not_nil)).trans
          (huniq_nbr c'.penultimate (c'.adj_penultimate hc'.not_nil).symm).symm)
    · have hedges_G₂ : ∀ e ∈ c.edges, e ∈ G₂.edgeSet := by
        intro e he
        induction e using Sym2.inductionOn with | _ a b =>
        have hab : G₁.Adj a b := c.adj_of_mem_edges he
        have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges he
        have hb : b ∈ c.support := c.snd_mem_support_of_mem_edges he
        rcases (hadj_G₁ a b).mp hab with hs | hq
        · exfalso
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hu (h1 ▸ ha)
          · exact hu (h1 ▸ hb)
        · exact G₂.mem_edgeSet.mpr hq
      exact ih (c.transfer G₂ hedges_G₂) ((Walk.isCycle_transfer hedges_G₂).mpr hc)

private lemma cycle_subset_graphicRank_ge {V : Type*} [Fintype V]
    {S : SimpleGraph V} {v₀ : V} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    {A' : Finset (Sym2 V)} (hA' : A' ⊆ subgraphEdgeFinset c.toSubgraph) :
    A'.card - (if A'.card = c.length then 1 else 0) ≤ graphicRank V A' := by
  classical
  let E_C := subgraphEdgeFinset c.toSubgraph
  have hEC_card : E_C.card = c.length := card_subgraphEdgeFinset_cycle hc
  have hproper : ∀ B' : Finset (Sym2 V), B' ⊆ E_C → B'.card < c.length →
      graphicRank V B' = B'.card := by
    intro B' hB' hBlt
    have hlt : B'.card < E_C.card := hEC_card.symm ▸ hBlt
    have hss : B' ⊂ E_C := Finset.ssubset_iff_subset_ne.mpr
      ⟨hB', fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨e₀, he₀_EC, he₀_notB⟩ := Finset.exists_of_ssubset hss
    have he₀_edges : e₀ ∈ c.edges := by
      rwa [mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph] at he₀_EC
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp he₀_edges
    rw [c.getElem_edges hi_len] at hi_eq
    rw [c.length_edges] at hi_len
    let u := c.getVert i
    have hu : u ∈ c.support := c.getVert_mem_support i
    let c' := c.rotate u hu
    have hc' : c'.IsCycle := hc.rotate hu
    have hidx : c.support.idxOf u = i := by
      have h1 : c.dropLast.length + 1 = c.length := c.length_dropLast_add_one hc.not_nil
      rw [← h1] at hi_len
      have hdrop_len : i ≤ c.dropLast.length := Nat.le_of_lt_succ hi_len
      have hu_drop : u = c.dropLast.getVert i := by
        rw [Walk.dropLast, Walk.take_getVert, Nat.min_eq_right (by omega)]
      have hmem_drop : u ∈ c.dropLast.support := hu_drop ▸ c.dropLast.getVert_mem_support i
      have hsupp_cat : c.support = c.dropLast.support ++ [v₀] :=
        (c.support_dropLast_concat hc.not_nil).symm
      rw [hsupp_cat, List.idxOf_append_of_mem hmem_drop]
      have hlt_supp : c.dropLast.support.idxOf u < c.dropLast.support.length :=
        List.idxOf_lt_length_of_mem hmem_drop
      have hlen_supp : c.dropLast.support.length = c.dropLast.length + 1 :=
        Walk.length_support c.dropLast
      rw [hlen_supp] at hlt_supp
      exact hc.isPath_dropLast.getVert_injOn (Nat.le_of_lt_succ hlt_supp) hdrop_len
        ((c.dropLast.getVert_support_idxOf hmem_drop).trans hu_drop)
    have hsnd_c' : c'.snd = c.getVert (i + 1) := by
      change ((c.dropUntil u hu).append (c.takeUntil u hu)).getVert 1 = c.getVert (i + 1)
      have hdu_len : (c.dropUntil u hu).length = c.length - i := by
        rw [Walk.length_dropUntil, hidx]
      rw [Walk.getVert_append]
      split_ifs with h1
      · rw [Walk.dropUntil_eq_drop, Walk.getVert_copy, Walk.drop_getVert, hidx]
      · have hi_last : i + 1 = c.length := by omega
        have h1' : 1 - (c.dropUntil u hu).length = 0 := by omega
        rw [h1', Walk.getVert_zero, hi_last, c.getVert_length]
    obtain ⟨w, hadj, p, h_c'⟩ := Walk.not_nil_iff.mp hc'.not_nil
    have hw : w = c.getVert (i + 1) := by
      have hsnd : (Walk.cons hadj p).snd = w := p.getVert_zero
      rw [← h_c', hsnd_c'] at hsnd
      exact hsnd.symm
    have he₀_first : s(u, w) = e₀ := hw ▸ hi_eq
    obtain ⟨hp, _⟩ := (Walk.cons_isCycle_iff p hadj).mp (h_c' ▸ hc')
    have hB'_sub_p : B' ⊆ p.edges.toFinset := by
      intro e he
      have he_EC : e ∈ E_C := hB' he
      rw [mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph,
        ← (c.rotate_edges u hu).mem_iff] at he_EC
      change e ∈ c'.edges at he_EC
      rw [h_c', Walk.edges_cons, List.mem_cons, he₀_first] at he_EC
      rcases he_EC with rfl | hep
      · exact False.elim (he₀_notB he)
      · exact List.mem_toFinset.mpr hep
    have hle_graph : edgeSubgraph B' ≤ p.toSubgraph.spanningCoe := fun a b hab ↦
      p.mem_edges_toSubgraph.mpr
        (List.mem_toFinset.mp (hB'_sub_p (edgeSubgraph_adj B' a b |>.mp hab).1))
    have hB'_acyc : (edgeSubgraph B').IsAcyclic :=
      (isAcyclic_spanningCoe_toSubgraph_of_isPath p hp).anti hle_graph
    have hB'_diag : ∀ e ∈ B', ¬ e.IsDiag := fun e he ↦
      S.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet
        (c.mem_edges_toSubgraph.mp ((mem_subgraphEdgeFinset_iff).mp (hB' he))))
    exact graphicRank_eq_card_of_isAcyclic hB'_diag hB'_acyc
  by_cases hfull : A'.card = c.length
  · rw [ite_eq_left hfull, hfull]
    have hpos : 0 < E_C.card := by rw [hEC_card]; exact lt_of_lt_of_le (by omega) hc.three_le_length
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
    have herase_sub : E_C.erase e₀ ⊆ E_C := Finset.erase_subset e₀ E_C
    have herase_card : (E_C.erase e₀).card = c.length - 1 := by
      rw [Finset.card_erase_of_mem he₀, hEC_card]
    have hrank_erase := hproper (E_C.erase e₀) herase_sub (by omega)
    have hA'_eq : A' = E_C := Finset.eq_of_subset_of_card_le hA' (by omega)
    rw [hA'_eq]
    have hle1 := hrank_erase.symm.trans_le (graphicRank_mono herase_sub)
    omega
  · rw [ite_eq_right hfull, Nat.sub_zero]
    have hle : A'.card ≤ c.length := hEC_card ▸ Finset.card_le_card hA'
    exact le_of_eq (hproper A' hA' (by omega)).symm

private def pairZeroBool {V : Type*} (g : V → ℤ) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y ↦ decide (g x = g y), fun _ _ ↦ by simp only [eq_comm]⟩

@[simp]
private lemma pairZeroBool_mk {V : Type*} (g : V → ℤ) (x y : V) :
    pairZeroBool g s(x, y) = decide (g x = g y) :=
  rfl

private lemma walk_zeroEdge_parity {V : Type*} {S : SimpleGraph V} (g : V → ℤ)
    (hg : ∀ ⦃x y : V⦄, S.Adj x y → |g x - g y| ≤ 1) :
    ∀ {u v : V} (p : S.Walk u v),
      Even (g v - g u) ↔ Even (p.edges.countP (fun e ↦ !pairZeroBool g e))
  | u, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    have ih := walk_zeroEdge_parity g hg q
    have hsplit : g v - g u = (g w - g u) + (g v - g w) := by ring
    rw [hsplit, Int.even_add, ih, Walk.edges_cons, List.countP_cons, pairZeroBool_mk]
    by_cases huw : g u = g w
    · simp [huw]
    · have hadj' := abs_le.mp (hg hadj)
      have hodd : ¬ Even (g w - g u) := by
        rw [Int.not_even_iff_odd]
        rcases (by omega : g w - g u = 1 ∨ g w - g u = -1) with h | h <;> rw [h]
        · exact odd_one
        · exact odd_neg_one
      simp [huw, hodd, Nat.even_add_one]

private lemma list_countP_add_countP_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.countP p + l.countP (fun x ↦ !p x) = l.length
  | [] => rfl
  | a :: l => by
    have ih := list_countP_add_countP_not p l
    cases hpa : p a <;> simp [hpa] <;> omega

private lemma cycle_zeroEdge_parity {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} {v₀ : V} {c : S.Walk v₀ v₀} (hc : c.IsCycle) (g : V → ℤ)
    (hg : ∀ ⦃x y : V⦄, S.Adj x y → |g x - g y| ≤ 1) :
    (Odd c.length → Odd (zeroEdgeSet S g ∩ subgraphEdgeFinset c.toSubgraph).card) ∧
      (Even c.length → Even (zeroEdgeSet S g ∩ subgraphEdgeFinset c.toSubgraph).card) := by
  have hev_not : Even (c.edges.countP (fun e ↦ !pairZeroBool g e)) :=
    (walk_zeroEdge_parity g hg c).mp (by simp)
  have hsum_len : c.edges.countP (fun e ↦ pairZeroBool g e) +
      c.edges.countP (fun e ↦ !pairZeroBool g e) = c.length := by
    rw [← Walk.length_edges c]
    exact list_countP_add_countP_not (fun e ↦ pairZeroBool g e) c.edges
  have hcard_eq : (zeroEdgeSet S g ∩ subgraphEdgeFinset c.toSubgraph).card =
      c.edges.countP (fun e ↦ pairZeroBool g e) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      (hc.isTrail.edges_nodup.filter _)]
    congr 1; ext e
    rw [Finset.mem_inter, mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph,
      List.mem_toFinset, List.mem_filter]
    induction e using Sym2.inductionOn with | _ x y =>
    rw [mk_mem_zeroEdgeSet_iff, pairZeroBool_mk, decide_eq_true_eq]
    refine ⟨fun ⟨⟨_, hxy⟩, he⟩ ↦ ⟨he, hxy⟩, fun ⟨he, hxy⟩ ↦
      ⟨⟨S.mem_edgeSet.mp (c.edges_subset_edgeSet he), hxy⟩, he⟩⟩
  rw [hcard_eq]
  refine ⟨fun hodd ↦ ?_, fun hev ↦ ?_⟩
  · by_contra hev_zero
    rw [Nat.not_odd_iff_even] at hev_zero
    exact (Nat.not_even_iff_odd.mpr hodd) (hsum_len ▸ hev_zero.add hev_not)
  · by_contra hodd_zero
    rw [Nat.not_even_iff_odd] at hodd_zero
    exact (Nat.not_odd_iff_even.mpr hev) (hsum_len ▸ hodd_zero.add_even hev_not)

end CycleHelpers

/-! ### 3. Even-Cycle Weight Comparison via Fourier Boundary Inequality -/

section EvenCycleComparison

private lemma two_mul_choose_two_mul_le : ∀ r : ℕ, 1 ≤ r → 2 * Nat.choose (2 * r) r ≤ 2 ^ (2 * r)
  | 0, hr => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := two_mul_choose_two_mul_le (k + 1) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (k + 1))
    have h1 := Nat.add_one_mul_choose_eq (2 * (k + 1) + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq (2 * (k + 1)) (k + 1)
    have hsym : Nat.choose (2 * (k + 1) + 1) (k + 1 + 1) =
        Nat.choose (2 * (k + 1) + 1) (k + 1) := by
      rw [← Nat.choose_symm (by omega : k + 1 + 1 ≤ 2 * (k + 1) + 1)]; congr 1; omega
    rw [hsym] at h2
    have hpow : 2 ^ (2 * (k + 2)) = 4 * 2 ^ (2 * (k + 1)) := by
      rw [show 2 * (k + 2) = 2 * (k + 1) + 2 by ring, pow_add]; ring
    rw [hpow, show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by ring]
    nlinarith

private lemma card_walkPartialSum_eq_zero (r : ℕ) :
    (Finset.univ.filter (fun s : Fin (2 * r) → Bool ↦ walkPartialSum s (2 * r) = 0)).card =
      Nat.choose (2 * r) r := by
  let T : (Fin (2 * r) → Bool) → Finset (Fin (2 * r)) :=
    fun s ↦ Finset.univ.filter (fun i ↦ s i = true)
  have hsum_eq : ∀ s : Fin (2 * r) → Bool,
      walkPartialSum s (2 * r) = 2 * ((T s).card : ℤ) - ((2 * r : ℕ) : ℤ) := fun s ↦ by
    rw [walkPartialSum_def]
    have h1 : (∑ i : Fin (2 * r), if (i : ℕ) < 2 * r then
        (if s i then (1 : ℤ) else -1) else 0) =
        ∑ i : Fin (2 * r), ((if s i = true then (2 : ℤ) else 0) - 1) :=
      Finset.sum_congr rfl fun i _ ↦ by cases hsi : s i <;> simp [i.2]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    simp [T, Finset.sum_const, mul_comm]
  have hfilt_eq : Finset.univ.filter (fun s : Fin (2 * r) → Bool ↦ walkPartialSum s (2 * r) = 0) =
      Finset.univ.filter (fun s : Fin (2 * r) → Bool ↦ (T s).card = r) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_eq s]; omega
  rw [hfilt_eq]
  refine (Finset.card_bij (fun s _ ↦ T s)
    (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
    (fun s₁ _ s₂ _ h ↦ funext fun i ↦ Bool.eq_iff_iff.mpr
      (by simpa [T] using Finset.ext_iff.mp h i))
    (fun A hA ↦ ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [T, Finset.filter_mem_eq_inter] using (Finset.mem_powersetCard.mp hA).2⟩, by
      ext i; simp [T]⟩)).trans ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma reachable_deleteEdges_of_cycle {B : Type*} [Fintype B]
    {S : SimpleGraph B} (hS : S.Connected) {v₀ : B} (c : S.Walk v₀ v₀) :
    let E_C := subgraphEdgeFinset c.toSubgraph
    let H := S.deleteEdges (E_C : Set (Sym2 B))
    let U : Set B := c.toSubgraph.verts
    U.Nonempty ∧ ∀ x : B, ∃ u ∈ U, H.Reachable x u := by
  classical
  intro E_C H U
  refine ⟨⟨v₀, c.start_mem_verts_toSubgraph⟩, fun x ↦ ?_⟩
  obtain ⟨p⟩ := hS.preconnected x v₀
  obtain ⟨u, p₁, _, rfl, hu, hp₁, _⟩ := Walk.exists_eq_append_of_exists_mem_support
    c.support.toFinset p ⟨v₀, p.end_mem_support, List.mem_toFinset.mpr c.start_mem_support⟩
  rw [List.mem_toFinset, ← c.mem_verts_toSubgraph] at hu
  refine ⟨u, hu, ⟨p₁.toDeleteEdges (E_C : Set (Sym2 B)) fun e he ↦ ?_⟩⟩
  rw [Finset.mem_coe, mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph]
  intro hec
  induction e using Sym2.inductionOn with | _ a b =>
  have hab : a ≠ b := (p₁.adj_of_mem_edges he).ne
  have ha_p : a ∈ p₁.support := p₁.fst_mem_support_of_mem_edges he
  have hb_p : b ∈ p₁.support := p₁.snd_mem_support_of_mem_edges he
  have ha_c : a ∈ c.support := c.fst_mem_support_of_mem_edges hec
  have hb_c : b ∈ c.support := c.snd_mem_support_of_mem_edges hec
  by_cases hau : a = u
  · exact hp₁ b hb_p (fun h ↦ hab (hau.trans h.symm)) (List.mem_toFinset.mpr hb_c)
  · exact hp₁ a ha_p hau (List.mem_toFinset.mpr ha_c)

private noncomputable def cycleBoundaryFn {B : Type*} [DecidableEq B]
    {S : SimpleGraph B} {v₀ : B} (c : S.Walk v₀ v₀) (s : Fin c.length → Bool) (x : B) : ℤ :=
  if x ∈ c.support then walkPartialSum s (c.support.idxOf x) else 0

private lemma walkPartialSum_eq_of_getVert_eq {B : Type*}
    {S : SimpleGraph B} {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    {s : Fin c.length → Bool} (hs : walkPartialSum s c.length = 0)
    {i j : ℕ} (hi : i ≤ c.length) (hj : j ≤ c.length)
    (hvert : c.getVert i = c.getVert j) :
    walkPartialSum s i = walkPartialSum s j := by
  have hinj := hc.getVert_injOn'
  have hlen3 := hc.three_le_length
  rcases eq_or_lt_of_le hi with rfl | hi' <;> rcases eq_or_lt_of_le hj with rfl | hj'
  · rfl
  · have h0 : c.getVert 0 = c.getVert j := c.getVert_zero.trans (c.getVert_length.symm.trans hvert)
    have hj0 : 0 = j := hinj (Nat.zero_le _) (Nat.le_sub_one_of_lt hj') h0
    subst hj0; rw [hs, walkPartialSum_zero]
  · have h0 : c.getVert i = c.getVert 0 := hvert.trans (c.getVert_length.trans c.getVert_zero.symm)
    have hi0 : i = 0 := hinj (Nat.le_sub_one_of_lt hi') (Nat.zero_le _) h0
    subst hi0; rw [walkPartialSum_zero, hs]
  · rw [hinj (Nat.le_sub_one_of_lt hi') (Nat.le_sub_one_of_lt hj') hvert]

private lemma cycleBoundaryFn_getVert {B : Type*} [DecidableEq B]
    {S : SimpleGraph B} {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    {s : Fin c.length → Bool} (hs : walkPartialSum s c.length = 0)
    {i : ℕ} (hi : i ≤ c.length) :
    cycleBoundaryFn c s (c.getVert i) = walkPartialSum s i := by
  have hmem : c.getVert i ∈ c.support := c.getVert_mem_support i
  rw [cycleBoundaryFn, ite_eq_left hmem]
  have hidx_le : c.support.idxOf (c.getVert i) ≤ c.length := by
    have hlt := List.idxOf_lt_length_of_mem hmem; rw [Walk.length_support] at hlt; omega
  exact walkPartialSum_eq_of_getVert_eq hc hs hidx_le hi (c.getVert_support_idxOf hmem)

private lemma cycleBoundaryFn_edge_weight {B : Type*} [DecidableEq B]
    {S : SimpleGraph B} {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    {s : Fin c.length → Bool} (hs : walkPartialSum s c.length = 0)
    (lam : Sym2 B → ℝ) {e : Sym2 B} (he : e ∈ c.edges) :
    (∀ x y : B, s(x, y) = e → |cycleBoundaryFn c s x - cycleBoundaryFn c s y| = 1) ∧
      edgeWeightOnPair lam (cycleBoundaryFn c s) e = 1 := by
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp he
  rw [c.getElem_edges hk] at hkeq; rw [c.length_edges] at hk
  have hdiff : cycleBoundaryFn c s (c.getVert (k + 1)) - cycleBoundaryFn c s (c.getVert k) =
      if s ⟨k, hk⟩ then 1 else -1 := by
    rw [cycleBoundaryFn_getVert hc hs (by omega), cycleBoundaryFn_getVert hc hs (by omega),
      walkPartialSum_succ_of_lt s hk]; ring
  have habs :
      |cycleBoundaryFn c s (c.getVert k) - cycleBoundaryFn c s (c.getVert (k + 1))| = 1 := by
    rw [abs_sub_comm, hdiff]; cases s ⟨k, hk⟩ <;> simp
  refine ⟨fun x y hxy ↦ ?_, ?_⟩
  · rw [← hkeq, Sym2.eq_iff] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact habs
    · rw [abs_sub_comm]; exact habs
  · rw [← hkeq, edgeWeightOnPair_mk, edgeModelStepWeight_def]
    have hne0 :
        cycleBoundaryFn c s (c.getVert k) - cycleBoundaryFn c s (c.getVert (k + 1)) ≠ 0 := by
      omega
    rw [ite_eq_right hne0, ite_eq_left habs]

private lemma mem_boundaryExtensions_zero_iff_cycle_all_zero {B : Type*} [Fintype B] [DecidableEq B]
    {S : SimpleGraph B} (hS : S.Connected) {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    (g : B → ℤ) :
    let E_C := subgraphEdgeFinset c.toSubgraph
    let H := S.deleteEdges (E_C : Set (Sym2 B))
    let U : Set B := c.toSubgraph.verts
    (g ∈ lazyHeights S v₀ ∧ (zeroEdgeSet S g ∩ E_C).card = c.length) ↔
      g ∈ boundaryExtensions H U 0 := by
  intro E_C H U
  obtain ⟨hU_ne, hU_meet⟩ := reachable_deleteEdges_of_cycle hS c
  rw [mem_lazyHeights_iff hS, mem_boundaryExtensions_iff hU_ne hU_meet]
  have hEC_card : E_C.card = c.length := card_subgraphEdgeFinset_cycle hc
  constructor
  · rintro ⟨⟨hg0, hgLip⟩, hcard⟩
    have hEC_sub : E_C ⊆ zeroEdgeSet S g := by
      have hinter : zeroEdgeSet S g ∩ E_C = E_C :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hinter ▸ Finset.inter_subset_left
    refine ⟨fun u hu ↦ ?_, fun x y hxy ↦ hgLip (S.deleteEdges_le _ hxy)⟩
    obtain ⟨p⟩ := c.toSubgraph_connected.preconnected
      ⟨v₀, c.start_mem_verts_toSubgraph⟩ ⟨u, hu⟩
    suffices ∀ {a b : c.toSubgraph.verts} (q : c.toSubgraph.coe.Walk a b), g a.1 = g b.1 from
      (this p).symm.trans hg0
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      have hmem : s(x.1, y.1) ∈ E_C :=
        (mem_subgraphEdgeFinset_iff).mpr (c.toSubgraph.mem_edgeSet.mpr hxy)
      exact (mk_mem_zeroEdgeSet_iff.mp (hEC_sub hmem)).2.trans ih
  · rintro ⟨hgU, hgH⟩
    have hg0 : g v₀ = 0 := hgU v₀ c.start_mem_verts_toSubgraph
    have hgLip : ∀ ⦃x y : B⦄, S.Adj x y → |g x - g y| ≤ 1 := by
      intro x y hxy
      by_cases he : s(x, y) ∈ E_C
      · have he_sub : c.toSubgraph.Adj x y :=
          c.toSubgraph.mem_edgeSet.mp ((mem_subgraphEdgeFinset_iff).mp he)
        rw [hgU x he_sub.fst_mem, hgU y he_sub.snd_mem]; simp
      · exact hgH x y (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩)
    refine ⟨⟨hg0, hgLip⟩, ?_⟩
    have hinter : zeroEdgeSet S g ∩ E_C = E_C := by
      rw [Finset.inter_eq_right]
      intro e he
      induction e using Sym2.inductionOn with | _ x y =>
      have he_sub : c.toSubgraph.Adj x y :=
        c.toSubgraph.mem_edgeSet.mp ((mem_subgraphEdgeFinset_iff).mp he)
      exact mk_mem_zeroEdgeSet_iff.mpr
        ⟨c.toSubgraph.adj_sub he_sub, (hgU x he_sub.fst_mem).trans (hgU y he_sub.snd_mem).symm⟩
    rw [hinter, hEC_card]

private lemma mem_boundaryExtensions_cycleBoundaryFn_iff {B : Type*} [Fintype B] [DecidableEq B]
    {S : SimpleGraph B} (hS : S.Connected) {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle)
    (g : B → ℤ) :
    let E_C := subgraphEdgeFinset c.toSubgraph
    let H := S.deleteEdges (E_C : Set (Sym2 B))
    let U : Set B := c.toSubgraph.verts
    let S_zero := Finset.univ.filter (fun s : Fin c.length → Bool ↦ walkPartialSum s c.length = 0)
    (g ∈ lazyHeights S v₀ ∧ (zeroEdgeSet S g ∩ E_C).card = 0) ↔
      ∃ s ∈ S_zero, g ∈ boundaryExtensions H U (cycleBoundaryFn c s) := by
  intro E_C H U S_zero
  obtain ⟨hU_ne, hU_meet⟩ := reachable_deleteEdges_of_cycle hS c
  rw [mem_lazyHeights_iff hS]
  constructor
  · rintro ⟨⟨hg0, hgLip⟩, hcard⟩
    have hdisj : Disjoint (zeroEdgeSet S g) E_C :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcard)
    let s : Fin c.length → Bool := fun k ↦
      decide (g (c.getVert (k.1 + 1)) - g (c.getVert k.1) = 1)
    have hwalk : ∀ i ≤ c.length, g (c.getVert i) = walkPartialSum s i := by
      intro i
      induction i with
      | zero => intro _; rw [c.getVert_zero, walkPartialSum_zero, hg0]
      | succ j ih =>
        intro hj
        have ihj := ih (by omega)
        have hadj : S.Adj (c.getVert j) (c.getVert (j + 1)) := c.adj_getVert_succ hj
        have hmem_EC : s(c.getVert j, c.getVert (j + 1)) ∈ E_C :=
          (mem_subgraphEdgeFinset_iff).mpr (c.mem_edges_toSubgraph.mpr
            ((Walk.mk_mem_edges_iff_exists (u' := c.getVert j)
              (v' := c.getVert (j + 1)) c).mpr ⟨j, hj, rfl⟩))
        have hnot_zero : s(c.getVert j, c.getVert (j + 1)) ∉ zeroEdgeSet S g :=
          Finset.disjoint_right.mp hdisj hmem_EC
        have hne : g (c.getVert j) ≠ g (c.getVert (j + 1)) := fun heq ↦
          hnot_zero (mk_mem_zeroEdgeSet_iff.mpr ⟨hadj, heq⟩)
        have hle := abs_le.mp (hgLip hadj)
        rw [walkPartialSum_succ_of_lt s hj]
        by_cases h1 : g (c.getVert (j + 1)) - g (c.getVert j) = 1
        · have hs1 : s ⟨j, hj⟩ = true := decide_eq_true h1; simp [hs1]; omega
        · have hs1 : s ⟨j, hj⟩ = false := decide_eq_false h1; simp [hs1]; omega
    have hs_zero : walkPartialSum s c.length = 0 := by
      rw [← hwalk c.length le_rfl, c.getVert_length, hg0]
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_zero⟩,
      (mem_boundaryExtensions_iff hU_ne hU_meet).mpr ⟨fun u hu ↦ ?_, fun x y hxy ↦
        hgLip (S.deleteEdges_le _ hxy)⟩⟩
    rw [c.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hu
    obtain ⟨i, rfl, hi⟩ := hu
    rw [hwalk i hi, cycleBoundaryFn_getVert hc hs_zero hi]
  · rintro ⟨s, hs, hg⟩
    have hs_zero : walkPartialSum s c.length = 0 := (Finset.mem_filter.mp hs).2
    obtain ⟨hgU, hgH⟩ := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hg
    have hg0 : g v₀ = 0 := by
      rw [hgU v₀ c.start_mem_verts_toSubgraph]
      conv_lhs => arg 3; rw [← c.getVert_zero]
      rw [cycleBoundaryFn_getVert hc hs_zero (Nat.zero_le _), walkPartialSum_zero]
    have hgLip : ∀ ⦃x y : B⦄, S.Adj x y → |g x - g y| ≤ 1 := by
      intro x y hxy
      by_cases he : s(x, y) ∈ E_C
      · have he_edges : s(x, y) ∈ c.edges :=
          c.mem_edges_toSubgraph.mp ((mem_subgraphEdgeFinset_iff).mp he)
        have hxU : x ∈ U := c.mem_verts_toSubgraph.mpr (c.fst_mem_support_of_mem_edges he_edges)
        have hyU : y ∈ U := c.mem_verts_toSubgraph.mpr (c.snd_mem_support_of_mem_edges he_edges)
        rw [hgU x hxU, hgU y hyU]
        exact le_of_eq ((cycleBoundaryFn_edge_weight hc hs_zero (fun _ ↦ 1) he_edges).1 x y rfl)
      · exact hgH x y (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩)
    refine ⟨⟨hg0, hgLip⟩,
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_)⟩
    rw [Finset.mem_inter, mem_subgraphEdgeFinset_iff, c.mem_edges_toSubgraph] at he
    induction e using Sym2.inductionOn with | _ x y =>
    have hxy := (mk_mem_zeroEdgeSet_iff.mp he.1).2
    have hxU : x ∈ U := c.mem_verts_toSubgraph.mpr (c.fst_mem_support_of_mem_edges he.2)
    have hyU : y ∈ U := c.mem_verts_toSubgraph.mpr (c.snd_mem_support_of_mem_edges he.2)
    have habs := (cycleBoundaryFn_edge_weight hc hs_zero (fun _ ↦ 1) he.2).1 x y rfl
    rw [← hgU x hxU, ← hgU y hyU, hxy, sub_self, abs_zero] at habs
    omega

private lemma boundaryExtensions_cycleBoundaryFn_disjoint {B : Type*} [Fintype B] [DecidableEq B]
    {S : SimpleGraph B} (hS : S.Connected) {v₀ : B} {c : S.Walk v₀ v₀} (hc : c.IsCycle) :
    let E_C := subgraphEdgeFinset c.toSubgraph
    let H := S.deleteEdges (E_C : Set (Sym2 B))
    let U : Set B := c.toSubgraph.verts
    let S_zero := Finset.univ.filter (fun s : Fin c.length → Bool ↦ walkPartialSum s c.length = 0)
    (S_zero : Set (Fin c.length → Bool)).PairwiseDisjoint
      (fun s ↦ boundaryExtensions H U (cycleBoundaryFn c s)) := by
  intro E_C H U S_zero s₁ hs₁ s₂ hs₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro g hg₁ hg₂
  obtain ⟨hU_ne, hU_meet⟩ := reachable_deleteEdges_of_cycle hS c
  have hg₁' := ((mem_boundaryExtensions_iff hU_ne hU_meet).mp hg₁).1
  have hg₂' := ((mem_boundaryExtensions_iff hU_ne hU_meet).mp hg₂).1
  have hs₁_zero : walkPartialSum s₁ c.length = 0 := (Finset.mem_filter.mp hs₁).2
  have hs₂_zero : walkPartialSum s₂ c.length = 0 := (Finset.mem_filter.mp hs₂).2
  apply hne; ext ⟨k, hk⟩
  have hk_eq : cycleBoundaryFn c s₁ (c.getVert k) = cycleBoundaryFn c s₂ (c.getVert k) :=
    (hg₁' _ (c.mem_verts_toSubgraph.mpr (c.getVert_mem_support k))).symm.trans
      (hg₂' _ (c.mem_verts_toSubgraph.mpr (c.getVert_mem_support k)))
  have hk1_eq : cycleBoundaryFn c s₁ (c.getVert (k + 1)) =
      cycleBoundaryFn c s₂ (c.getVert (k + 1)) :=
    (hg₁' _ (c.mem_verts_toSubgraph.mpr (c.getVert_mem_support (k + 1)))).symm.trans
      (hg₂' _ (c.mem_verts_toSubgraph.mpr (c.getVert_mem_support (k + 1))))
  rw [cycleBoundaryFn_getVert hc hs₁_zero (by omega),
    cycleBoundaryFn_getVert hc hs₂_zero (by omega)] at hk_eq hk1_eq
  have h1 := walkPartialSum_succ_of_lt s₁ hk
  have h2 := walkPartialSum_succ_of_lt s₂ hk
  cases hs1k : s₁ ⟨k, hk⟩ <;> cases hs2k : s₂ ⟨k, hk⟩ <;> simp_all

private lemma even_cycle_zero_vs_all_zero_prob {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V)
    [instEdge : Fintype (auxGraph G B).edgeSet] (hBip : (auxGraph G B).IsBipartite)
    {v₀ : B} {c : (auxGraph G B).Walk v₀ v₀} (hc : c.IsCycle) (hev : Even c.length) :
    let S := auxGraph G B
    let E_C := subgraphEdgeFinset c.toSubgraph
    let μ := auxZeroSetPMF G hG hBW hcard v₀
    let P_0 := ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ (A ∩ E_C).card = c.length), (μ A).toReal
    let P_star := ∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ (A ∩ E_C).card = 0), (μ A).toReal
    2 * P_star ≤ P_0 := by
  classical
  intro S E_C μ P_0 P_star
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  let H := S.deleteEdges (E_C : Set (Sym2 B))
  let U : Set B := c.toSubgraph.verts
  obtain ⟨hU_ne, hU_meet⟩ := reachable_deleteEdges_of_cycle hS c
  let lam := bipartiteAuxEdgeLambda G B W
  have hBip' : (bipartiteAuxGraph G B).IsBipartite := by rwa [bipartiteAuxGraph_eq_auxGraph]
  have hlam_S : ∀ e ∈ S.edgeFinset, 2 ≤ lam e := fun e he ↦
    @two_le_bipartiteAuxEdgeLambda_of_mem_edgeFinset V _ G B W instEdge hBW hBip' e he
  have hEC_sub : E_C ⊆ S.edgeFinset := subgraphEdgeFinset_cycle_subset c
  have hH_edges : H.edgeFinset = S.edgeFinset \ E_C := SimpleGraph.edgeFinset_deleteEdges E_C
  have hdisj_EH : Disjoint E_C H.edgeFinset := hH_edges ▸ disjoint_sdiff_self_right
  have hunion_EH : E_C ∪ H.edgeFinset = S.edgeFinset :=
    hH_edges ▸ Finset.union_sdiff_of_subset hEC_sub
  have hlam_H : ∀ e ∈ H.edgeFinset, 2 ≤ lam e := fun e he ↦
    hlam_S e (Finset.mem_sdiff.mp (hH_edges ▸ he)).1
  have hweight_factor : ∀ g ∈ lazyHeights S v₀,
      (2 : ℝ) ^ constNeighborCount G W g =
        (2 : ℝ) ^ singleNeighborCount G B W *
          (∏ e ∈ E_C, edgeWeightOnPair lam g e) *
          (∏ e ∈ H.edgeFinset, edgeWeightOnPair lam g e) := fun g hg ↦ by
    have hg_lazy := (mem_lazyHeights_iff hS).mp hg
    have htwo : (2 : ℝ) ^ constNeighborCount G W g =
        (2 : ℝ) ^ singleNeighborCount G B W *
          ∏ e ∈ S.edgeFinset, edgeWeightOnPair lam g e :=
      @two_pow_constNeighborCount_eq V _ G B W _ instEdge hBW hBip' g hg_lazy.2
    rw [htwo, ← hunion_EH, Finset.prod_union hdisj_EH, mul_assoc]
  have hboundary_sum : ∀ (h : B → ℤ),
      h v₀ = 0 →
      (∀ x y : B, s(x, y) ∈ E_C → |h x - h y| ≤ 1) →
      (∑ g ∈ boundaryExtensions H U h, (2 : ℝ) ^ constNeighborCount G W g) =
        (2 : ℝ) ^ singleNeighborCount G B W *
          (∏ e ∈ E_C, edgeWeightOnPair lam h e) *
          boundaryPartition H U lam h := by
    intro h hv₀ hLipC
    rw [boundaryPartition_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hg_mem : g ∈ lazyHeights S v₀ := by
      rw [mem_lazyHeights_iff hS]
      obtain ⟨hgU, hgH⟩ := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hg
      refine ⟨(hgU v₀ c.start_mem_verts_toSubgraph).trans hv₀, fun x y hxy ↦ ?_⟩
      by_cases he : s(x, y) ∈ E_C
      · have he_sub : c.toSubgraph.Adj x y :=
          c.toSubgraph.mem_edgeSet.mp ((mem_subgraphEdgeFinset_iff).mp he)
        rw [hgU x he_sub.fst_mem, hgU y he_sub.snd_mem]
        exact hLipC x y he
      · exact hgH x y (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩)
    rw [hweight_factor g hg_mem]
    have hEC_eq : (∏ e ∈ E_C, edgeWeightOnPair lam g e) =
        ∏ e ∈ E_C, edgeWeightOnPair lam h e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      induction e using Sym2.inductionOn with | _ x y =>
      have he_sub : c.toSubgraph.Adj x y :=
        c.toSubgraph.mem_edgeSet.mp ((mem_subgraphEdgeFinset_iff).mp he)
      obtain ⟨hgU, _⟩ := (mem_boundaryExtensions_iff hU_ne hU_meet).mp hg
      rw [edgeWeightOnPair_mk, edgeWeightOnPair_mk, hgU x he_sub.fst_mem, hgU y he_sub.snd_mem]
    rw [hEC_eq]
  let W_single : ℝ := (2 : ℝ) ^ singleNeighborCount G B W
  let Z_H0 : ℝ := boundaryPartition H U lam 0
  have hW_single_nonneg : 0 ≤ W_single := by positivity
  have hZ_H0_nonneg : 0 ≤ Z_H0 :=
    boundaryPartition_nonneg H U lam (fun e he ↦ by linarith [hlam_H e he]) 0
  have hW0_sum : (∑ g ∈ (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = c.length),
      (2 : ℝ) ^ constNeighborCount G W g) =
      W_single * (∏ e ∈ E_C, lam e) * Z_H0 := by
    have hfilt : (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = c.length) =
        boundaryExtensions H U 0 := by
      ext g; rw [Finset.mem_filter]; exact mem_boundaryExtensions_zero_iff_cycle_all_zero hS hc g
    rw [hfilt, hboundary_sum 0 rfl (fun _ _ _ ↦ by simp)]
    simp [W_single, Z_H0]
  let S_zero := Finset.univ.filter (fun s : Fin c.length → Bool ↦ walkPartialSum s c.length = 0)
  have hWstar_sum : (∑ g ∈ (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = 0),
      (2 : ℝ) ^ constNeighborCount G W g) ≤
      (S_zero.card : ℝ) * (W_single * Z_H0) := by
    have hfilt : (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = 0) =
        S_zero.biUnion (fun s ↦ boundaryExtensions H U (cycleBoundaryFn c s)) := by
      ext g; rw [Finset.mem_filter, Finset.mem_biUnion]
      exact mem_boundaryExtensions_cycleBoundaryFn_iff hS hc g
    rw [hfilt, Finset.sum_biUnion (boundaryExtensions_cycleBoundaryFn_disjoint hS hc)]
    have hterm_le : ∀ s ∈ S_zero,
        (∑ g ∈ boundaryExtensions H U (cycleBoundaryFn c s),
          (2 : ℝ) ^ constNeighborCount G W g) ≤ W_single * Z_H0 := by
      intro s hs
      have hs_zero : walkPartialSum s c.length = 0 := (Finset.mem_filter.mp hs).2
      have hv₀ : cycleBoundaryFn c s v₀ = 0 := by
        conv_lhs => arg 3; rw [← c.getVert_zero]
        rw [cycleBoundaryFn_getVert hc hs_zero (Nat.zero_le _), walkPartialSum_zero]
      have hLipC : ∀ x y : B, s(x, y) ∈ E_C →
          |cycleBoundaryFn c s x - cycleBoundaryFn c s y| ≤ 1 := fun x y he ↦ le_of_eq
        ((cycleBoundaryFn_edge_weight hc hs_zero lam
          (c.mem_edges_toSubgraph.mp ((mem_subgraphEdgeFinset_iff).mp he))).1 x y rfl)
      rw [hboundary_sum (cycleBoundaryFn c s) hv₀ hLipC]
      have hprod1 : (∏ e ∈ E_C, edgeWeightOnPair lam (cycleBoundaryFn c s) e) = 1 :=
        Finset.prod_eq_one fun e he ↦ (cycleBoundaryFn_edge_weight hc hs_zero lam
          (c.mem_edges_toSubgraph.mp ((mem_subgraphEdgeFinset_iff).mp he))).2
      rw [hprod1, mul_one]
      exact mul_le_mul_of_nonneg_left
        (boundaryPartition_le_zero H U hU_ne hU_meet lam hlam_H (cycleBoundaryFn c s))
        hW_single_nonneg
    exact (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  obtain ⟨r, hr⟩ := hev
  have hr2 : c.length = 2 * r := by omega
  have hr1 : 1 ≤ r := by have := hc.three_le_length; omega
  have hS_zero_card : S_zero.card = Nat.choose (2 * r) r := by
    dsimp only [S_zero]
    have hgen : ∀ (m : ℕ) (_ : m = 2 * r),
        (Finset.univ.filter (fun s : Fin m → Bool ↦ walkPartialSum s m = 0)).card =
          Nat.choose (2 * r) r := by rintro m rfl; exact card_walkPartialSum_eq_zero r
    exact hgen c.length hr2
  have hlam_prod : (2 : ℝ) ^ (2 * r) ≤ ∏ e ∈ E_C, lam e := by
    have h1 : (∏ _e ∈ E_C, (2 : ℝ)) ≤ ∏ e ∈ E_C, lam e := by
      gcongr with e he; exact hlam_S e (hEC_sub he)
    rwa [Finset.prod_const, card_subgraphEdgeFinset_cycle hc, hr2] at h1
  have hbinom_le : 2 * (S_zero.card : ℝ) ≤ ∏ e ∈ E_C, lam e := by
    have hnat : (2 * (S_zero.card : ℝ)) ≤ (2 : ℝ) ^ (2 * r) := by
      rw [hS_zero_card]; exact_mod_cast two_mul_choose_two_mul_le r hr1
    exact hnat.trans hlam_prod
  have hP_eq : ∀ target : ℕ,
      (∑ A ∈ S.edgeFinset.powerset.filter (fun A ↦ (A ∩ E_C).card = target), (μ A).toReal) =
        ((standardHeights G v₀.1).card : ℝ)⁻¹ *
          ∑ g ∈ (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = target),
            (2 : ℝ) ^ constNeighborCount G W g := fun target ↦ by
    have hsum := sum_auxZeroSetPMF_mul_eq_lazy G hG hBW hcard v₀
      (fun A ↦ if (A ∩ E_C).card = target then (1 : ℝ) else 0)
    simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hsum
    exact hsum
  dsimp only [P_star, P_0]
  rw [hP_eq 0, hP_eq c.length, hW0_sum]
  have hstd_nonneg : (0 : ℝ) ≤ ((standardHeights G v₀.1).card : ℝ)⁻¹ := by positivity
  calc
    2 * (((standardHeights G v₀.1).card : ℝ)⁻¹ *
        ∑ g ∈ (lazyHeights S v₀).filter (fun g ↦ (zeroEdgeSet S g ∩ E_C).card = 0),
          (2 : ℝ) ^ constNeighborCount G W g)
      ≤ 2 * (((standardHeights G v₀.1).card : ℝ)⁻¹ * ((S_zero.card : ℝ) * (W_single * Z_H0))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWstar_sum hstd_nonneg) (by norm_num)
    _ = ((standardHeights G v₀.1).card : ℝ)⁻¹ *
        ((2 * (S_zero.card : ℝ)) * (W_single * Z_H0)) := by ring
    _ ≤ ((standardHeights G v₀.1).card : ℝ)⁻¹ *
        ((∏ e ∈ E_C, lam e) * (W_single * Z_H0)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbinom_le (mul_nonneg hW_single_nonneg hZ_H0_nonneg))
          hstd_nonneg
    _ = ((standardHeights G v₀.1).card : ℝ)⁻¹ * (W_single * (∏ e ∈ E_C, lam e) * Z_H0) := by ring

end EvenCycleComparison

/-! ### 4. Pointwise Rank Certificates and Main Rank Surplus Theorem -/

section MainTheorem

private lemma odd_cycle_pointwise_rank_ineq {ℓ Z q : ℕ}
    (hℓ : 3 ≤ ℓ) (hZpos : 1 ≤ Z) (hZle : Z ≤ ℓ)
    (hq : Z - (if Z = ℓ then 1 else 0) ≤ q) :
    ((ℓ : ℝ) - 2) * (Z : ℝ) + 1 ≤ ((ℓ : ℝ) - 1) * (q : ℝ) := by
  have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ; linarith
  by_cases hZℓ : Z = ℓ
  · subst Z; rw [ite_eq_left rfl] at hq
    have hq' : (ℓ : ℝ) - 1 ≤ (q : ℝ) := by
      have h1 : ((ℓ - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
    nlinarith
  · rw [ite_eq_right hZℓ] at hq
    have hq' : (Z : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZpos
    nlinarith

private lemma even_cycle_pointwise_rank_ineq {ℓ Z q : ℕ}
    (hℓ : 4 ≤ ℓ) (hZev : Even Z) (hZle : Z ≤ ℓ)
    (hq : Z - (if Z = ℓ then 1 else 0) ≤ q) :
    ((ℓ : ℝ) - 4) * (Z : ℝ) + 2 + (if Z = ℓ then (1 : ℝ) else 0) -
      (if Z = 0 then (2 : ℝ) else 0) ≤ ((ℓ : ℝ) - 3) * (q : ℝ) := by
  have hℓ3 : (0 : ℝ) ≤ (ℓ : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ; linarith
  by_cases hZ0 : Z = 0
  · subst Z
    have hne : (0 : ℕ) ≠ ℓ := by omega
    rw [Nat.cast_zero, mul_zero, zero_add, ite_eq_right hne, add_zero, ite_eq_left rfl, sub_self]
    exact mul_nonneg hℓ3 (Nat.cast_nonneg q)
  · rw [ite_eq_right hZ0, sub_zero]
    by_cases hZℓ : Z = ℓ
    · subst Z; rw [ite_eq_left rfl] at hq; rw [ite_eq_left rfl]
      have hq' : (ℓ : ℝ) - 1 ≤ (q : ℝ) := by
        have h1 : ((ℓ - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
      nlinarith
    · rw [ite_eq_right hZℓ] at hq; rw [ite_eq_right hZℓ, add_zero]
      have hZ2 : 2 ≤ Z := by obtain ⟨k, rfl⟩ := hZev; omega
      have hZ2R : (2 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ2
      have hq' : (Z : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
      nlinarith

private lemma sum_auxZeroSetPMF_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] :
    (∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal) = 1 := by
  classical
  have hsum := sum_auxZeroSetPMF_mul_eq_lazy G hG hBW hcard b₀ (fun _ ↦ (1 : ℝ))
  simp_rw [mul_one] at hsum
  have hcongr : (∑ g ∈ lazyHeights (auxGraph G B) b₀, (2 : ℝ) ^ constNeighborCount G W g) =
      ∑ g ∈ lazyHeights (auxGraph G B) b₀,
        auxZeroSetWeight G B W (zeroEdgeSet (auxGraph G B) g) :=
    Finset.sum_congr rfl fun g _ ↦ (auxZeroSetWeight_zeroEdgeSet hBW g).symm
  rw [hsum, hcongr, sum_weightedLazyPMF_auxZeroSetWeight_eq G hG hBW hcard b₀]
  have hne : ((standardHeights G b₀.1).card : ℝ) ≠ 0 := by
    have hnonempty : (standardHeights G b₀.1).Nonempty :=
      (standardHeights_nonempty_iff hG b₀.1).mpr hBW.isBipartite
    exact Nat.cast_ne_zero.mpr hnonempty.card_pos.ne'
  exact inv_mul_cancel₀ hne

private lemma rank_surplus_from_cycle_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (v₀ : B)
    [Fintype (auxGraph G B).edgeSet] {E_C F : Finset (Sym2 B)}
    (hF_sub : F ⊆ (auxGraph G B).edgeFinset)
    (hF_ext : ∀ A : Finset (Sym2 B), graphicRank B (A ∩ E_C) + (A ∩ F).card ≤ graphicRank B A)
    {ℓ k d : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ d) (hF_card' : F.card + ℓ = d + 1)
    (hEqC : ((ℓ : ℝ) - 1) / 2 + 1 / (2 * (k : ℝ)) ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard v₀ A).toReal * (graphicRank B (A ∩ E_C) : ℝ)) :
    (d : ℝ) / 2 + 1 / (2 * (d : ℝ)) ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard v₀ A).toReal * (graphicRank B A : ℝ) := by
  let μ := auxZeroSetPMF G hG hBW hcard v₀
  let P := (auxGraph G B).edgeFinset.powerset
  have hEZF : (F.card : ℝ) / 2 ≤ ∑ A ∈ P, (μ A).toReal * ((A ∩ F).card : ℝ) :=
    sum_auxZeroSetPMF_inter_card G hG hBW hcard v₀ hF_sub
  have hsplit : (∑ A ∈ P, (μ A).toReal * (graphicRank B (A ∩ E_C) : ℝ)) +
      (∑ A ∈ P, (μ A).toReal * ((A ∩ F).card : ℝ)) ≤
      ∑ A ∈ P, (μ A).toReal * (graphicRank B A : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ ↦ ?_
    rw [← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hF_ext A)) ENNReal.toReal_nonneg
  have hF_real : ((ℓ : ℝ) - 1) / 2 + (F.card : ℝ) / 2 = (d : ℝ) / 2 := by
    have hcast : ((F.card + ℓ : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := congrArg Nat.cast hF_card'
    push_cast at hcast; linarith
  have hkd_le : (k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hk_le
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hinv_le : 1 / (2 * (d : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith

private lemma odd_cycle_surplus_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hbip : ¬ (auxGraph G B).IsBipartite) :
    ((Fintype.card B - 1 : ℕ) : ℝ) / 2 + 1 / (2 * ((Fintype.card B - 1 : ℕ) : ℝ)) ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (graphicRank B A : ℝ) := by
  classical
  set d : ℕ := Fintype.card B - 1
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  obtain ⟨v₀, c, hc, hodd⟩ := exists_odd_isCycle_of_not_isBipartite hbip
  let ℓ := c.length
  have hℓ3 : 3 ≤ ℓ := hc.three_le_length
  have hℓ_le : ℓ ≤ Fintype.card B := length_cycle_le_card hc
  let E_C := subgraphEdgeFinset c.toSubgraph
  have hEC_sub : E_C ⊆ S.edgeFinset := subgraphEdgeFinset_cycle_subset c
  have hEC_card : E_C.card = ℓ := card_subgraphEdgeFinset_cycle hc
  obtain ⟨F, hF_edge, _, hF_card, hF_ext⟩ :=
    exists_extend_local_forest hS c.toSubgraph c.toSubgraph_connected
  have hF_sub : F ⊆ S.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hF_edge he)
  have hF_card' : F.card + ℓ = d + 1 := by rw [card_verts_toSubgraph_cycle hc] at hF_card; omega
  let μ := auxZeroSetPMF G hG hBW hcard b₀
  let P := S.edgeFinset.powerset
  let E_qC : ℝ := ∑ A ∈ P, (μ A).toReal * (graphicRank B (A ∩ E_C) : ℝ)
  let E_ZC : ℝ := ∑ A ∈ P, (μ A).toReal * ((A ∩ E_C).card : ℝ)
  have hpt : ∀ A ∈ P, (μ A).toReal * (((ℓ : ℝ) - 2) * ((A ∩ E_C).card : ℝ) + 1) ≤
      (μ A).toReal * (((ℓ : ℝ) - 1) * (graphicRank B (A ∩ E_C) : ℝ)) := by
    intro A _
    by_cases hsupp : A ∈ μ.support
    · dsimp only [μ] at hsupp
      rw [auxZeroSetPMF_def, PMF.mem_support_map_iff] at hsupp
      obtain ⟨g, hg, rfl⟩ := hsupp
      have hg_lazy := (mem_lazyHeights_iff hS).mp (support_weightedLazyPMF_subset _ _ _ _ hg)
      have hZ_pos : 1 ≤ (zeroEdgeSet S g ∩ E_C).card :=
        Odd.pos ((cycle_zeroEdge_parity hc g hg_lazy.2).1 hodd)
      have hZ_le : (zeroEdgeSet S g ∩ E_C).card ≤ ℓ :=
        hEC_card ▸ Finset.card_le_card Finset.inter_subset_right
      exact mul_le_mul_of_nonneg_left (odd_cycle_pointwise_rank_ineq hℓ3 hZ_pos hZ_le
        (cycle_subset_graphicRank_ge hc Finset.inter_subset_right)) ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hsupp; simp [μ, hsupp]
  have hsum_pt : ((ℓ : ℝ) - 2) * E_ZC + 1 ≤ ((ℓ : ℝ) - 1) * E_qC := by
    have hle := Finset.sum_le_sum hpt
    have hrew : ∀ A : Finset (Sym2 B),
        (μ A).toReal * (((ℓ : ℝ) - 2) * ((A ∩ E_C).card : ℝ) + 1) =
          ((ℓ : ℝ) - 2) * ((μ A).toReal * ((A ∩ E_C).card : ℝ)) + (μ A).toReal :=
      fun _ ↦ by ring
    have hL : (∑ A ∈ P, (μ A).toReal * (((ℓ : ℝ) - 2) * ((A ∩ E_C).card : ℝ) + 1)) =
        ((ℓ : ℝ) - 2) * E_ZC + 1 := by
      rw [Finset.sum_congr rfl fun A _ ↦ hrew A, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      exact sum_auxZeroSetPMF_one G hG hBW hcard b₀
    have hR : (∑ A ∈ P, (μ A).toReal * (((ℓ : ℝ) - 1) * (graphicRank B (A ∩ E_C) : ℝ))) =
        ((ℓ : ℝ) - 1) * E_qC := by
      dsimp only [E_qC]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hL, hR] at hle
  have hEZC : (ℓ : ℝ) / 2 ≤ E_ZC := by
    dsimp only [E_ZC, P, μ]; rw [← hEC_card]
    exact sum_auxZeroSetPMF_inter_card G hG hBW hcard b₀ hEC_sub
  have hℓ2_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ3; linarith
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ3; linarith
  have hEqC : ((ℓ : ℝ) - 1) / 2 + 1 / (2 * ((ℓ - 1 : ℕ) : ℝ)) ≤ E_qC := by
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have h1 : ((ℓ : ℝ) - 2) * ((ℓ : ℝ) / 2) + 1 ≤ ((ℓ : ℝ) - 1) * E_qC := by nlinarith
    have hid : ((ℓ : ℝ) - 2) * ((ℓ : ℝ) / 2) + 1 =
        ((ℓ : ℝ) - 1) * (((ℓ : ℝ) - 1) / 2 + 1 / (2 * ((ℓ : ℝ) - 1))) := by
      have hne : (ℓ : ℝ) - 1 ≠ 0 := hℓ1_pos.ne'; field_simp; ring
    rw [hid] at h1
    exact le_of_mul_le_mul_left h1 hℓ1_pos
  exact rank_surplus_from_cycle_bound G hG hBW hcard b₀ hF_sub hF_ext
    (by omega) (by omega) hF_card' hEqC

private lemma even_cycle_surplus_aux {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hbip : (auxGraph G B).IsBipartite)
    (hcyc : ¬ (auxGraph G B).IsAcyclic) :
    ((Fintype.card B - 1 : ℕ) : ℝ) / 2 + 1 / (2 * ((Fintype.card B - 1 : ℕ) : ℝ)) ≤
      ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
        (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (graphicRank B A : ℝ) := by
  classical
  set d : ℕ := Fintype.card B - 1
  let S := auxGraph G B
  have hS : S.Connected := auxGraph_connected hG hBW hcard
  obtain ⟨v₀, c, hc, hev⟩ := exists_even_isCycle_of_isBipartite_not_isAcyclic hbip hcyc
  let ℓ := c.length
  have hℓ4 : 4 ≤ ℓ := by have h3 := hc.three_le_length; obtain ⟨r, hr⟩ := hev; omega
  have hℓ_le : ℓ ≤ Fintype.card B := length_cycle_le_card hc
  rw [auxZeroSetPMF_eq_of_root G hG hBW hcard b₀ v₀]
  let E_C := subgraphEdgeFinset c.toSubgraph
  have hEC_sub : E_C ⊆ S.edgeFinset := subgraphEdgeFinset_cycle_subset c
  have hEC_card : E_C.card = ℓ := card_subgraphEdgeFinset_cycle hc
  obtain ⟨F, hF_edge, _, hF_card, hF_ext⟩ :=
    exists_extend_local_forest hS c.toSubgraph c.toSubgraph_connected
  have hF_sub : F ⊆ S.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hF_edge he)
  have hF_card' : F.card + ℓ = d + 1 := by rw [card_verts_toSubgraph_cycle hc] at hF_card; omega
  let μ := auxZeroSetPMF G hG hBW hcard v₀
  let P := S.edgeFinset.powerset
  let E_qC : ℝ := ∑ A ∈ P, (μ A).toReal * (graphicRank B (A ∩ E_C) : ℝ)
  let E_ZC : ℝ := ∑ A ∈ P, (μ A).toReal * ((A ∩ E_C).card : ℝ)
  let P_0 : ℝ := ∑ A ∈ P.filter (fun A ↦ (A ∩ E_C).card = ℓ), (μ A).toReal
  let P_star : ℝ := ∑ A ∈ P.filter (fun A ↦ (A ∩ E_C).card = 0), (μ A).toReal
  have hP_ineq : 2 * P_star ≤ P_0 :=
    even_cycle_zero_vs_all_zero_prob G hG hBW hcard hbip hc hev
  have hpt : ∀ A ∈ P, (μ A).toReal *
      (((ℓ : ℝ) - 4) * ((A ∩ E_C).card : ℝ) + 2 +
        (if (A ∩ E_C).card = ℓ then (1 : ℝ) else 0) -
        (if (A ∩ E_C).card = 0 then (2 : ℝ) else 0)) ≤
      (μ A).toReal * (((ℓ : ℝ) - 3) * (graphicRank B (A ∩ E_C) : ℝ)) := by
    intro A _
    by_cases hsupp : A ∈ μ.support
    · dsimp only [μ] at hsupp
      rw [auxZeroSetPMF_def, PMF.mem_support_map_iff] at hsupp
      obtain ⟨g, hg, rfl⟩ := hsupp
      have hg_lazy := (mem_lazyHeights_iff hS).mp (support_weightedLazyPMF_subset _ _ _ _ hg)
      have hZ_ev := (cycle_zeroEdge_parity hc g hg_lazy.2).2 hev
      have hZ_le : (zeroEdgeSet S g ∩ E_C).card ≤ ℓ :=
        hEC_card ▸ Finset.card_le_card Finset.inter_subset_right
      exact mul_le_mul_of_nonneg_left (even_cycle_pointwise_rank_ineq hℓ4 hZ_ev hZ_le
        (cycle_subset_graphicRank_ge hc Finset.inter_subset_right)) ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hsupp; simp [μ, hsupp]
  have hsum_pt : ((ℓ : ℝ) - 4) * E_ZC + 2 + P_0 - 2 * P_star ≤ ((ℓ : ℝ) - 3) * E_qC := by
    have hle := Finset.sum_le_sum hpt
    have hL : (∑ A ∈ P, (μ A).toReal *
        (((ℓ : ℝ) - 4) * ((A ∩ E_C).card : ℝ) + 2 +
          (if (A ∩ E_C).card = ℓ then (1 : ℝ) else 0) -
          (if (A ∩ E_C).card = 0 then (2 : ℝ) else 0))) =
        ((ℓ : ℝ) - 4) * E_ZC + 2 + P_0 - 2 * P_star := by
      dsimp only [E_ZC, μ]
      have hrew : ∀ A : Finset (Sym2 B), (auxZeroSetPMF G hG hBW hcard v₀ A).toReal *
          (((ℓ : ℝ) - 4) * ((A ∩ E_C).card : ℝ) + 2 +
            (if (A ∩ E_C).card = ℓ then (1 : ℝ) else 0) -
            (if (A ∩ E_C).card = 0 then (2 : ℝ) else 0)) =
          ((ℓ : ℝ) - 4) * ((auxZeroSetPMF G hG hBW hcard v₀ A).toReal * ((A ∩ E_C).card : ℝ)) +
            2 * (auxZeroSetPMF G hG hBW hcard v₀ A).toReal +
            (if (A ∩ E_C).card = ℓ then (auxZeroSetPMF G hG hBW hcard v₀ A).toReal else 0) -
            2 * (if (A ∩ E_C).card = 0 then (auxZeroSetPMF G hG hBW hcard v₀ A).toReal else 0) :=
        fun A ↦ by split_ifs <;> ring
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hP0 : (∑ A ∈ P, if (A ∩ E_C).card = ℓ then
          (auxZeroSetPMF G hG hBW hcard v₀ A).toReal else 0) = P_0 :=
        (Finset.sum_filter _ _).symm
      have hPstar : (∑ A ∈ P, if (A ∩ E_C).card = 0 then
          (auxZeroSetPMF G hG hBW hcard v₀ A).toReal else 0) = P_star :=
        (Finset.sum_filter _ _).symm
      rw [hP0, hPstar]
      dsimp only [P]
      rw [sum_auxZeroSetPMF_one G hG hBW hcard v₀, mul_one]
    have hR : (∑ A ∈ P, (μ A).toReal * (((ℓ : ℝ) - 3) * (graphicRank B (A ∩ E_C) : ℝ))) =
        ((ℓ : ℝ) - 3) * E_qC := by
      dsimp only [E_qC]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hL, hR] at hle
  have hEZC : (ℓ : ℝ) / 2 ≤ E_ZC := by
    dsimp only [E_ZC, P, μ]; rw [← hEC_card]
    exact sum_auxZeroSetPMF_inter_card G hG hBW hcard v₀ hEC_sub
  have hℓ4_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) - 4 := by
    have : (4 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ4; linarith
  have hℓ3_pos : (0 : ℝ) < (ℓ : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ4; linarith
  have hEqC : ((ℓ : ℝ) - 1) / 2 + 1 / (2 * ((ℓ - 3 : ℕ) : ℝ)) ≤ E_qC := by
    have hcast : ((ℓ - 3 : ℕ) : ℝ) = (ℓ : ℝ) - 3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hcast]
    have h1 : ((ℓ : ℝ) - 4) * ((ℓ : ℝ) / 2) + 2 ≤ ((ℓ : ℝ) - 3) * E_qC := by nlinarith
    have hid : ((ℓ : ℝ) - 4) * ((ℓ : ℝ) / 2) + 2 =
        ((ℓ : ℝ) - 3) * (((ℓ : ℝ) - 1) / 2 + 1 / (2 * ((ℓ : ℝ) - 3))) := by
      have hne : (ℓ : ℝ) - 3 ≠ 0 := hℓ3_pos.ne'; field_simp; ring
    rw [hid] at h1
    exact le_of_mul_le_mul_left h1 hℓ3_pos
  exact rank_surplus_from_cycle_bound G hG hBW hcard v₀ hF_sub hF_ext
    (by omega) (by omega) hF_card' hEqC

/-- Rank surplus in a cyclic auxiliary graph (`\label{prop:bhm-surplus}`): if `auxGraph G B`
contains a cycle, then `d = |B| - 1 \ge 2` and the expected graphic rank under `auxZeroSetPMF` is
at least `d / 2 + 1 / (2 * d)`. -/
theorem bhm_rank_surplus {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hcyc : ¬ (auxGraph G B).IsAcyclic) :
    let d : ℕ := Fintype.card B - 1
    2 ≤ d ∧ Fintype.card B = d + 1 ∧
      (d : ℝ) / 2 + 1 / (2 * (d : ℝ)) ≤
        ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
          (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (edgeRank B A : ℝ) := by
  have hcard3 : 3 ≤ Fintype.card B := by
    obtain ⟨v, c, hc⟩ := by
      simpa only [SimpleGraph.isAcyclic_iff_forall_not_isCycle, not_forall, not_not] using hcyc
    exact hc.three_le_length.trans (length_cycle_le_card hc)
  refine ⟨by omega, by omega, ?_⟩
  change _ ≤ ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
    (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (graphicRank B A : ℝ)
  by_cases hbip : (auxGraph G B).IsBipartite
  · exact even_cycle_surplus_aux G hG hBW hcard b₀ hbip hcyc
  · exact odd_cycle_surplus_aux G hG hBW hcard b₀ hbip

/-- Rank surplus in a cyclic auxiliary graph expressed in terms of `graphicRank`. -/
theorem bhm_rank_surplus_graphicRank {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    [Fintype (auxGraph G B).edgeSet] (hcyc : ¬ (auxGraph G B).IsAcyclic) :
    2 ≤ Fintype.card B - 1 ∧
      ((Fintype.card B - 1 : ℕ) : ℝ) / 2 + 1 / (2 * ((Fintype.card B - 1 : ℕ) : ℝ)) ≤
        ∑ A ∈ (auxGraph G B).edgeFinset.powerset,
          (auxZeroSetPMF G hG hBW hcard b₀ A).toReal * (graphicRank B A : ℝ) := by
  have h := bhm_rank_surplus G hG hBW hcard b₀ hcyc
  exact ⟨h.1, h.2.2⟩

end MainTheorem

end Papers.arxiv_2609_19728

end
