/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Landi, A. Scaravelli, M. C. Tesi, C.
   Testa, "Spreading of pathological proteins through brain networks: a case study for
   Alzheimers disease", arXiv:2603.18755 (v1), https://arxiv.org/abs/2603.18755v1, DOI:
   https://doi.org/10.3934/mbe.2026024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Connectomes for Alzheimer's Disease Protein Spreading

This module formalizes the weighted connectome constructions from Sections 1, 3, and 5 of Landi,
Scaravelli, Tesi, and Testa (arXiv:2603.18755v1), built directly on Mathlib's `SimpleGraph`,
`SimpleGraph.Path`, `Matrix`, and `PaperLib.Combinatorics.WeightedGraph.Metric`'s
`SimpleGraph.Walk.weight`, `SimpleGraph.weightedDist`, and `SimpleGraph.IsPosEdgeWeight`.

Because undirected simple graphs permit closed walks and repeated-edge backtracking (which would
create infinitely many walks of bounded weight whenever lengths vanish or loops occur), the
admissible path sets $\mathcal{A}_{ij}$ of the cumulative connectome and cumulative kernel are
modeled on `SimpleGraph.Path u v` (simple paths with no repeated vertices), which is finite on
any finite vertex type via `SimpleGraph.Path.instFintype`.

## Main declarations

- **Benchmark constants**: `Papers.arxiv_2603_18755.budapestVertexCount`,
  `Papers.arxiv_2603_18755.stdProximityRadius`, `Papers.arxiv_2603_18755.stdProximityScale`,
  `Papers.arxiv_2603_18755.stdCumulativeRadius`, `Papers.arxiv_2603_18755.stdKernelScale`,
  `Papers.arxiv_2603_18755.stdSPKernelScale`, together with their `_def` and strict-positivity
  theorems.
- **Structural weights and matrices**:
  `Papers.arxiv_2603_18755.structuralWeightNL`, `Papers.arxiv_2603_18755.structuralWeightL`,
  `Papers.arxiv_2603_18755.isPosEdgeWeight_structuralWeightNL`,
  `Papers.arxiv_2603_18755.isPosEdgeWeight_structuralWeightL`,
  `Papers.arxiv_2603_18755.walk_weight_structuralWeightL`,
  `Papers.arxiv_2603_18755.weightMatrix`, `Papers.arxiv_2603_18755.isSymm_weightMatrix_iff`.
- **Intrinsic proximity connectome $\mathcal{G}_{\textsc{p}}$**:
  `Papers.arxiv_2603_18755.proximityGraph`, `Papers.arxiv_2603_18755.proximityGraph_le`,
  `Papers.arxiv_2603_18755.proximityGraph_mono`, `Papers.arxiv_2603_18755.proximityWeight`,
  `Papers.arxiv_2603_18755.proximityWeight_le_one`,
  `Papers.arxiv_2603_18755.proximityWeight_antitone_on_adj`,
  `Papers.arxiv_2603_18755.isPosEdgeWeight_proximityWeight`,
  `Papers.arxiv_2603_18755.literalProximityWeight`,
  `Papers.arxiv_2603_18755.erratum_literalProximityWeight_edgeless_one`.
- **Cumulative connectome $\mathcal{G}_{\textsc{c}}$ and cumulative connectivity**:
  `Papers.arxiv_2603_18755.admissiblePaths`, `Papers.arxiv_2603_18755.cumulativeGraph`,
  `Papers.arxiv_2603_18755.admissiblePathReverseEquiv`,
  `Papers.arxiv_2603_18755.cumulativeGraph_adj_iff_of_symm`,
  `Papers.arxiv_2603_18755.proximityGraph_le_cumulativeGraph`,
  `Papers.arxiv_2603_18755.cumulativeWeight`, `Papers.arxiv_2603_18755.reachableVertices`,
  `Papers.arxiv_2603_18755.structuralWeightNL_le_cumulativeWeight`,
  `Papers.arxiv_2603_18755.cumulativeGraph_adj_iff_pos_cumulativeWeight`,
  `Papers.arxiv_2603_18755.isPosEdgeWeight_cumulativeWeight`,
  `Papers.arxiv_2603_18755.cumulativeConnectivity`,
  `Papers.arxiv_2603_18755.cumulativeConnectivity_eq_sum_univ`.
- **Cumulative and shortest-path convolution kernels**:
  `Papers.arxiv_2603_18755.cumulativeKernel`, `Papers.arxiv_2603_18755.shortestPathKernel`,
  `Papers.arxiv_2603_18755.cumulativeKernel_le_one`,
  `Papers.arxiv_2603_18755.cumulativeKernel_strictAnti_of_lt`,
  `Papers.arxiv_2603_18755.shortestAdmissibleDist`,
  `Papers.arxiv_2603_18755.exists_admissiblePath_weight_eq_shortestAdmissibleDist`,
  `Papers.arxiv_2603_18755.weightedDist_le_shortestAdmissibleDist`,
  `Papers.arxiv_2603_18755.one_le_shortestPathKernel`,
  `Papers.arxiv_2603_18755.shortestPathKernel_le_card`,
  `Papers.arxiv_2603_18755.literalShortestPathKernel`,
  `Papers.arxiv_2603_18755.erratum_literalShortestPathKernel_unreachable_inflation`,
  `Papers.arxiv_2603_18755.erratum_literalShortestPathKernel_edgeless_inflation`.
- **Three-node path connectome witness**: `Papers.arxiv_2603_18755.path3Graph`,
  `Papers.arxiv_2603_18755.path3Length`, `Papers.arxiv_2603_18755.path3Fibers`,
  `Papers.arxiv_2603_18755.not_path3Graph_adj_zero_two`,
  `Papers.arxiv_2603_18755.not_proximityGraph_path3Graph_adj_zero_two`,
  `Papers.arxiv_2603_18755.cumulativeGraph_path3Graph_adj_zero_two`,
  `Papers.arxiv_2603_18755.cumulativeWeight_path3Graph_zero_two`,
  `Papers.arxiv_2603_18755.shortestAdmissibleDist_path3Graph_zero_two`,
  `Papers.arxiv_2603_18755.cumulativeConnectivity_path3Graph_zero`,
  `Papers.arxiv_2603_18755.cumulativeKernel_path3Graph_zero_lt_one`.

## Source correspondence

Corresponds to `main_arxiv_2.tex`:
- Section 1 (`main_arxiv_2.tex:128-137`): informal motivation for $\mathcal{G}_{\textsc{p}}$
  and $\mathcal{G}_{\textsc{c}}$.
- Section 3 (`\label{sect:connectome}`, `main_arxiv_2.tex:246-333`, `\eqref{eq:ws}`,
  `\eqref{eq:ws2}`, `\eqref{eq:kernel}`): Budapest vertex count $N = 1015$, structural weights
  $w_{\textsc{nl}}$ and $w_{\textsc{l}}$, proximity connectome $\mathcal{G}_{\textsc{p}}$,
  cumulative connectome $\mathcal{G}_{\textsc{c}}$, admissible paths $\mathcal{A}_{ij}$,
  reachability set $\mathcal{M}(i)$, cumulative connectivity $d_i$, and cumulative kernel
  $k_\tau(i)$.
- Section 5 (`\label{results}`, `main_arxiv_2.tex:446-447, 536-542`): benchmark scales
  $R_{\textsc{p}} = 25$, $\delta_{\textsc{p}} = 150$, $R_{\textsc{c}} = 30$,
  $\delta_{\textsc{k}} = 10^{-4}$, $\tilde{\delta}_{\textsc{k}} = 1$, and shortest-path kernel
  $k_\tau^{\textsc{sp}}(i)$.

## Formalization Notes

1. **Erratum 2 (unguarded proximity weight, `main_arxiv_2.tex:270-276`)**: the source formula
   defines $w_{\textsc{p}}(i, j) = \exp(-\ell_{ij}^2 / \delta_{\textsc{p}})$ whenever
   $\ell_{ij} \le R_{\textsc{p}}$, omitting the condition that $(i, j)$ be an edge of
   $\mathcal{G}$ (compare `main_arxiv_2.tex:128, 267-268`). For an edgeless graph on `Fin 2`
   with $\ell \equiv 0$, `Papers.arxiv_2603_18755.literalProximityWeight` evaluates to `1` on
   every pair, whereas `Papers.arxiv_2603_18755.proximityGraph` is `⊥` and
   `Papers.arxiv_2603_18755.proximityWeight` vanishes everywhere
   (`Papers.arxiv_2603_18755.erratum_literalProximityWeight_edgeless_one`).
2. **Shortest-path kernel reachability guard (`main_arxiv_2.tex:538-542`)**: the source sums
   $\exp(-\ell_{ij}^{\textsc{sp}} / \tilde{\delta}_{\textsc{k}})$ over all vertices $j$, leaving
   $\ell_{ij}^{\textsc{sp}}$ undefined when no admissible path connects $i$ to $j$. Under Lean's
   totalized `sInf ∅ = 0`, summing over `Finset.univ`
   (`Papers.arxiv_2603_18755.literalShortestPathKernel`) adds `+1` per unreachable vertex
   compared to summing over `Papers.arxiv_2603_18755.reachableVertices`
   (`Papers.arxiv_2603_18755.erratum_literalShortestPathKernel_unreachable_inflation`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18755

section BenchmarkConstants

/-- Number of vertices $N = 1015$ in the high-resolution Budapest Reference Connectome v3.0. -/
def budapestVertexCount : ℕ := 1015

/-- Definitional unfolding of `budapestVertexCount`. -/
lemma budapestVertexCount_def : budapestVertexCount = 1015 := rfl

/-- The Budapest Reference Connectome vertex count is strictly positive. -/
theorem budapestVertexCount_pos : 0 < budapestVertexCount := by rw [budapestVertexCount_def]; omega

/-- Benchmark intrinsic proximity radius $R_{\textsc{p}} = 25$. -/
def stdProximityRadius : ℝ := 25

/-- Definitional unfolding of `stdProximityRadius`. -/
lemma stdProximityRadius_def : stdProximityRadius = 25 := rfl

/-- The benchmark intrinsic proximity radius is strictly positive. -/
theorem stdProximityRadius_pos : 0 < stdProximityRadius := by rw [stdProximityRadius_def]; norm_num

/-- Benchmark intrinsic proximity scale $\delta_{\textsc{p}} = 150$. -/
def stdProximityScale : ℝ := 150

/-- Definitional unfolding of `stdProximityScale`. -/
lemma stdProximityScale_def : stdProximityScale = 150 := rfl

/-- The benchmark intrinsic proximity scale is strictly positive. -/
theorem stdProximityScale_pos : 0 < stdProximityScale := by rw [stdProximityScale_def]; norm_num

/-- Benchmark cumulative path-length threshold $R_{\textsc{c}} = 30$. -/
def stdCumulativeRadius : ℝ := 30

/-- Definitional unfolding of `stdCumulativeRadius`. -/
lemma stdCumulativeRadius_def : stdCumulativeRadius = 30 := rfl

/-- The benchmark cumulative path-length threshold is strictly positive. -/
theorem stdCumulativeRadius_pos : 0 < stdCumulativeRadius := by
  rw [stdCumulativeRadius_def]; norm_num

/-- Benchmark cumulative convolution kernel scale $\delta_{\textsc{k}} = 10^{-4}$. -/
noncomputable def stdKernelScale : ℝ := (1 : ℝ) / 10000

/-- Definitional unfolding of `stdKernelScale`. -/
lemma stdKernelScale_def : stdKernelScale = (1 : ℝ) / 10000 := rfl

/-- The benchmark cumulative convolution kernel scale is strictly positive. -/
theorem stdKernelScale_pos : 0 < stdKernelScale := by rw [stdKernelScale_def]; norm_num

/-- Benchmark shortest-path kernel scale $\tilde{\delta}_{\textsc{k}} = 1$. -/
def stdSPKernelScale : ℝ := 1

/-- Definitional unfolding of `stdSPKernelScale`. -/
lemma stdSPKernelScale_def : stdSPKernelScale = 1 := rfl

/-- The benchmark shortest-path kernel scale is strictly positive. -/
theorem stdSPKernelScale_pos : 0 < stdSPKernelScale := by rw [stdSPKernelScale_def]; norm_num

end BenchmarkConstants

section StructuralWeights

variable {V : Type*}

/-- Edge-guarded fiber-ratio structural weight $w_{\textsc{nl}}(i, j) = n_{ij} / \ell_{ij}$ on
edges of `G` and `0` on non-edges. -/
noncomputable def structuralWeightNL (G : SimpleGraph V) (n ℓ : V → V → ℝ) (i j : V) : ℝ :=
  by classical exact if G.Adj i j then n i j / ℓ i j else 0

/-- Definitional unfolding of `structuralWeightNL`. -/
lemma structuralWeightNL_def (G : SimpleGraph V) (n ℓ : V → V → ℝ) :
    structuralWeightNL G n ℓ =
      (fun i j ↦ by classical exact if G.Adj i j then n i j / ℓ i j else 0) := rfl

@[simp, grind =]
lemma structuralWeightNL_apply (G : SimpleGraph V) (n ℓ : V → V → ℝ) (i j : V) :
    structuralWeightNL G n ℓ i j =
      (by classical exact if G.Adj i j then n i j / ℓ i j else 0) := rfl

/-- On an edge of `G`, `structuralWeightNL` evaluates to `n i j / ℓ i j`. -/
lemma structuralWeightNL_of_adj {G : SimpleGraph V} {n ℓ : V → V → ℝ} {i j : V}
    (h : G.Adj i j) : structuralWeightNL G n ℓ i j = n i j / ℓ i j := by
  rw [structuralWeightNL_apply, ite_eq_left h]

/-- Off edges of `G`, `structuralWeightNL` vanishes. -/
lemma structuralWeightNL_of_not_adj {G : SimpleGraph V} {n ℓ : V → V → ℝ} {i j : V}
    (h : ¬ G.Adj i j) : structuralWeightNL G n ℓ i j = 0 := by
  rw [structuralWeightNL_apply, ite_eq_right h]

/-- On diagonal pairs `(i, i)`, `structuralWeightNL` vanishes. -/
lemma structuralWeightNL_self (G : SimpleGraph V) (n ℓ : V → V → ℝ) (i : V) :
    structuralWeightNL G n ℓ i i = 0 :=
  structuralWeightNL_of_not_adj (G.loopless.irrefl i)

/-- `structuralWeightNL` is nonnegative whenever fiber counts and lengths are nonnegative on edges
of `G`. -/
theorem structuralWeightNL_nonneg {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (i j : V) :
    0 ≤ structuralWeightNL G n ℓ i j := by
  by_cases hij : G.Adj i j
  · rw [structuralWeightNL_of_adj hij]; exact div_nonneg (hn hij) (hℓ hij)
  · rw [structuralWeightNL_of_not_adj hij]

/-- `structuralWeightNL` is strictly positive on an edge whenever both `n` and `ℓ` are positive
on that edge. -/
theorem structuralWeightNL_pos_of_adj {G : SimpleGraph V} {n ℓ : V → V → ℝ} {i j : V}
    (hij : G.Adj i j) (hn : 0 < n i j) (hℓ : 0 < ℓ i j) :
    0 < structuralWeightNL G n ℓ i j := by
  rw [structuralWeightNL_of_adj hij]; exact div_pos hn hℓ

/-- `structuralWeightNL` is symmetric whenever `n` and `ℓ` are symmetric. -/
theorem structuralWeightNL_symm (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) (i j : V) :
    structuralWeightNL G n ℓ i j = structuralWeightNL G n ℓ j i := by
  by_cases hij : G.Adj i j
  · rw [structuralWeightNL_of_adj hij, structuralWeightNL_of_adj hij.symm, hn i j, hℓ i j]
  · rw [structuralWeightNL_of_not_adj hij,
      structuralWeightNL_of_not_adj (fun hji ↦ hij hji.symm)]

/-- If `n` and `ℓ` are positive on edges and symmetric, `structuralWeightNL G n ℓ` is a
`SimpleGraph.IsPosEdgeWeight` on `G`. -/
theorem isPosEdgeWeight_structuralWeightNL (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < n x y)
    (hℓ_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < ℓ x y)
    (hn_symm : ∀ x y, n x y = n y x) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x) :
    G.IsPosEdgeWeight (structuralWeightNL G n ℓ) :=
  ⟨fun _ _ h ↦ structuralWeightNL_pos_of_adj h (hn_pos h) (hℓ_pos h),
    structuralWeightNL_symm G hn_symm hℓ_symm⟩

/-- Edge-guarded fiber-length structural weight $w_{\textsc{l}}(i, j) = \ell_{ij}$ on edges of
`G` and `0` on non-edges. -/
noncomputable def structuralWeightL (G : SimpleGraph V) (ℓ : V → V → ℝ) (i j : V) : ℝ :=
  by classical exact if G.Adj i j then ℓ i j else 0

/-- Definitional unfolding of `structuralWeightL`. -/
lemma structuralWeightL_def (G : SimpleGraph V) (ℓ : V → V → ℝ) :
    structuralWeightL G ℓ =
      (fun i j ↦ by classical exact if G.Adj i j then ℓ i j else 0) := rfl

@[simp, grind =]
lemma structuralWeightL_apply (G : SimpleGraph V) (ℓ : V → V → ℝ) (i j : V) :
    structuralWeightL G ℓ i j =
      (by classical exact if G.Adj i j then ℓ i j else 0) := rfl

/-- On an edge of `G`, `structuralWeightL` evaluates to `ℓ i j`. -/
lemma structuralWeightL_of_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {i j : V}
    (h : G.Adj i j) : structuralWeightL G ℓ i j = ℓ i j := by
  rw [structuralWeightL_apply, ite_eq_left h]

/-- Off edges of `G`, `structuralWeightL` vanishes. -/
lemma structuralWeightL_of_not_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {i j : V}
    (h : ¬ G.Adj i j) : structuralWeightL G ℓ i j = 0 := by
  rw [structuralWeightL_apply, ite_eq_right h]

/-- On diagonal pairs `(i, i)`, `structuralWeightL` vanishes. -/
lemma structuralWeightL_self (G : SimpleGraph V) (ℓ : V → V → ℝ) (i : V) :
    structuralWeightL G ℓ i i = 0 :=
  structuralWeightL_of_not_adj (G.loopless.irrefl i)

/-- `structuralWeightL` is nonnegative whenever `ℓ` is nonnegative on edges of `G`. -/
theorem structuralWeightL_nonneg {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (i j : V) :
    0 ≤ structuralWeightL G ℓ i j := by
  by_cases hij : G.Adj i j
  · rw [structuralWeightL_of_adj hij]; exact hℓ hij
  · rw [structuralWeightL_of_not_adj hij]

/-- `structuralWeightL` is strictly positive on an edge whenever `ℓ` is positive on that edge. -/
theorem structuralWeightL_pos_of_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {i j : V}
    (hij : G.Adj i j) (hℓ : 0 < ℓ i j) : 0 < structuralWeightL G ℓ i j := by
  rw [structuralWeightL_of_adj hij]; exact hℓ

/-- `structuralWeightL` is symmetric whenever `ℓ` is symmetric. -/
theorem structuralWeightL_symm (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (i j : V) :
    structuralWeightL G ℓ i j = structuralWeightL G ℓ j i := by
  by_cases hij : G.Adj i j
  · rw [structuralWeightL_of_adj hij, structuralWeightL_of_adj hij.symm, hℓ i j]
  · rw [structuralWeightL_of_not_adj hij, structuralWeightL_of_not_adj (fun hji ↦ hij hji.symm)]

/-- If `ℓ` is positive on edges and symmetric, `structuralWeightL G ℓ` is a
`SimpleGraph.IsPosEdgeWeight` on `G`. -/
theorem isPosEdgeWeight_structuralWeightL (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < ℓ x y) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x) :
    G.IsPosEdgeWeight (structuralWeightL G ℓ) :=
  ⟨fun _ _ h ↦ structuralWeightL_pos_of_adj h (hℓ_pos h), structuralWeightL_symm G hℓ_symm⟩

/-- Walk weights under `structuralWeightL G ℓ` equal walk weights under the raw function `ℓ`. -/
theorem walk_weight_structuralWeightL {G : SimpleGraph V} (ℓ : V → V → ℝ)
    {u v : V} (p : G.Walk u v) :
    p.weight (structuralWeightL G ℓ) = p.weight ℓ := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_cons,
      structuralWeightL_of_adj hadj, ih]

/-- Weighted adjacency matrix `Matrix.of w : Matrix V V ℝ` associated to a weight function `w`. -/
def weightMatrix (w : V → V → ℝ) : Matrix V V ℝ := Matrix.of w

/-- Definitional unfolding of `weightMatrix`. -/
lemma weightMatrix_def (w : V → V → ℝ) : weightMatrix w = Matrix.of w := rfl

@[simp, grind =]
lemma weightMatrix_apply (w : V → V → ℝ) (i j : V) : weightMatrix w i j = w i j := rfl

/-- `weightMatrix w` is symmetric if and only if `w` is symmetric. -/
theorem isSymm_weightMatrix_iff {w : V → V → ℝ} :
    (weightMatrix w).IsSymm ↔ ∀ i j, w i j = w j i := by
  rw [Matrix.IsSymm.ext_iff]; simp_rw [weightMatrix_apply, eq_comm]

/-- `weightMatrix w` has nonnegative entries whenever `w` is nonnegative. -/
theorem weightMatrix_nonneg {w : V → V → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i j : V) :
    0 ≤ weightMatrix w i j := by
  rw [weightMatrix_apply]; exact hw i j

end StructuralWeights

section IntrinsicProximityConnectome

variable {V : Type*}

/-- Intrinsic proximity graph $\mathcal{G}_{\textsc{p}}$ obtained by keeping edges `(i, j)` of
`G` satisfying `ℓ i j ≤ R_P` and `ℓ j i ≤ R_P` (automatically symmetric without assuming symmetry
of `ℓ`). -/
def proximityGraph (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P : ℝ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ℓ i j ≤ R_P ∧ ℓ j i ≤ R_P
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional unfolding of `proximityGraph`. -/
lemma proximityGraph_def (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P : ℝ) :
    proximityGraph G ℓ R_P =
      { Adj := fun i j ↦ G.Adj i j ∧ ℓ i j ≤ R_P ∧ ℓ j i ≤ R_P
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

@[simp, grind =]
lemma proximityGraph_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {R_P : ℝ} {i j : V} :
    (proximityGraph G ℓ R_P).Adj i j ↔ G.Adj i j ∧ ℓ i j ≤ R_P ∧ ℓ j i ≤ R_P :=
  Iff.rfl

/-- When `ℓ` is symmetric, adjacency in `proximityGraph` reduces to `G.Adj i j ∧ ℓ i j ≤ R_P`. -/
theorem proximityGraph_adj_of_symm {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) {R_P : ℝ} {i j : V} :
    (proximityGraph G ℓ R_P).Adj i j ↔ G.Adj i j ∧ ℓ i j ≤ R_P := by
  simp [proximityGraph_adj, hℓ j i]

/-- `proximityGraph G ℓ R_P` is a spanning subgraph of `G`. -/
theorem proximityGraph_le (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P : ℝ) :
    proximityGraph G ℓ R_P ≤ G :=
  fun _ _ h ↦ h.1

/-- `proximityGraph` is monotone in the proximity threshold `R_P`. -/
theorem proximityGraph_mono (G : SimpleGraph V) (ℓ : V → V → ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    proximityGraph G ℓ R₁ ≤ proximityGraph G ℓ R₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.1.trans hR, h.2.2.trans hR⟩

/-- Edge-guarded intrinsic proximity weight
$w_{\textsc{p}}(i, j) = \exp(-\ell_{ij}^2 / \delta_{\textsc{p}})$ on edges of
`proximityGraph G ℓ R_P` and `0` elsewhere. -/
noncomputable def proximityWeight (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_P δ_P : ℝ) (i j : V) : ℝ :=
  by classical exact
    if (proximityGraph G ℓ R_P).Adj i j then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0

/-- Definitional unfolding of `proximityWeight`. -/
lemma proximityWeight_def (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ) :
    proximityWeight G ℓ R_P δ_P =
      (fun i j ↦ by classical exact
        if (proximityGraph G ℓ R_P).Adj i j then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0) := rfl

@[simp, grind =]
lemma proximityWeight_apply (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ) (i j : V) :
    proximityWeight G ℓ R_P δ_P i j =
      (by classical exact
        if (proximityGraph G ℓ R_P).Adj i j then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0) := rfl

/-- On an edge of `proximityGraph G ℓ R_P`, `proximityWeight` evaluates to
`Real.exp (-((ℓ i j) ^ 2 / δ_P))`. -/
lemma proximityWeight_of_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {R_P δ_P : ℝ} {i j : V}
    (h : (proximityGraph G ℓ R_P).Adj i j) :
    proximityWeight G ℓ R_P δ_P i j = Real.exp (-((ℓ i j) ^ 2 / δ_P)) := by
  rw [proximityWeight_apply, ite_eq_left h]

/-- Off edges of `proximityGraph G ℓ R_P`, `proximityWeight` vanishes. -/
lemma proximityWeight_of_not_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {R_P δ_P : ℝ} {i j : V}
    (h : ¬ (proximityGraph G ℓ R_P).Adj i j) :
    proximityWeight G ℓ R_P δ_P i j = 0 := by
  rw [proximityWeight_apply, ite_eq_right h]

/-- On diagonal pairs `(i, i)`, `proximityWeight` vanishes. -/
lemma proximityWeight_self (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ) (i : V) :
    proximityWeight G ℓ R_P δ_P i i = 0 :=
  proximityWeight_of_not_adj ((proximityGraph G ℓ R_P).loopless.irrefl i)

/-- `proximityWeight` is everywhere nonnegative. -/
theorem proximityWeight_nonneg (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_P δ_P : ℝ) (i j : V) : 0 ≤ proximityWeight G ℓ R_P δ_P i j := by
  by_cases h : (proximityGraph G ℓ R_P).Adj i j
  · rw [proximityWeight_of_adj h]; exact (Real.exp_pos _).le
  · rw [proximityWeight_of_not_adj h]

/-- On every edge of `proximityGraph G ℓ R_P`, `proximityWeight` is strictly positive. -/
theorem proximityWeight_pos_of_adj {G : SimpleGraph V} {ℓ : V → V → ℝ} {R_P δ_P : ℝ} {i j : V}
    (h : (proximityGraph G ℓ R_P).Adj i j) : 0 < proximityWeight G ℓ R_P δ_P i j := by
  rw [proximityWeight_of_adj h]; exact Real.exp_pos _

/-- When `0 < δ_P`, `proximityWeight` is bounded above by `1`. -/
theorem proximityWeight_le_one (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P : ℝ)
    {δ_P : ℝ} (hδ : 0 < δ_P) (i j : V) :
    proximityWeight G ℓ R_P δ_P i j ≤ 1 := by
  by_cases h : (proximityGraph G ℓ R_P).Adj i j
  · rw [proximityWeight_of_adj h, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (sq_nonneg _) hδ.le
  · rw [proximityWeight_of_not_adj h]; exact zero_le_one

/-- `proximityWeight` is symmetric whenever `ℓ` is symmetric. -/
theorem proximityWeight_symm (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_P δ_P : ℝ) (i j : V) :
    proximityWeight G ℓ R_P δ_P i j = proximityWeight G ℓ R_P δ_P j i := by
  by_cases h : (proximityGraph G ℓ R_P).Adj i j
  · rw [proximityWeight_of_adj h, proximityWeight_of_adj h.symm, hℓ i j]
  · rw [proximityWeight_of_not_adj h, proximityWeight_of_not_adj (fun hji ↦ h hji.symm)]

/-- Intrinsically closer adjacent pairs receive at least as large a `proximityWeight` when
`0 < δ_P`. -/
theorem proximityWeight_antitone_on_adj {G : SimpleGraph V} {ℓ : V → V → ℝ}
    {R_P δ_P : ℝ} (hδ : 0 < δ_P) {x y u v : V}
    (hxy : (proximityGraph G ℓ R_P).Adj x y) (huv : (proximityGraph G ℓ R_P).Adj u v)
    (hle : |ℓ x y| ≤ |ℓ u v|) :
    proximityWeight G ℓ R_P δ_P u v ≤ proximityWeight G ℓ R_P δ_P x y := by
  rw [proximityWeight_of_adj huv, proximityWeight_of_adj hxy, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (sq_le_sq.mpr hle) hδ.le

/-- When `ℓ` is symmetric, `proximityWeight` defines a `SimpleGraph.IsPosEdgeWeight` on
`proximityGraph G ℓ R_P`. -/
theorem isPosEdgeWeight_proximityWeight (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_P δ_P : ℝ) :
    (proximityGraph G ℓ R_P).IsPosEdgeWeight (proximityWeight G ℓ R_P δ_P) :=
  ⟨fun _ _ h ↦ proximityWeight_pos_of_adj h, proximityWeight_symm G hℓ R_P δ_P⟩

/-- Unguarded proximity weight checking only `ℓ i j ≤ R_P` without requiring an edge of `G`. -/
noncomputable def literalProximityWeight (ℓ : V → V → ℝ) (R_P δ_P : ℝ) (i j : V) : ℝ :=
  by classical exact if ℓ i j ≤ R_P then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0

/-- Definitional unfolding of `literalProximityWeight`. -/
lemma literalProximityWeight_def (ℓ : V → V → ℝ) (R_P δ_P : ℝ) :
    literalProximityWeight ℓ R_P δ_P = fun i j ↦
      by classical exact if ℓ i j ≤ R_P then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0 := rfl

@[simp, grind =]
lemma literalProximityWeight_apply (ℓ : V → V → ℝ) (R_P δ_P : ℝ) (i j : V) :
    literalProximityWeight ℓ R_P δ_P i j =
      (by classical exact if ℓ i j ≤ R_P then Real.exp (-((ℓ i j) ^ 2 / δ_P)) else 0) := rfl

/-- **Erratum 2 witness**: on the edgeless graph `(⊥ : SimpleGraph (Fin 2))` with zero fiber
lengths and benchmark scales `stdProximityRadius`, `stdProximityScale`, the guarded connectome
`proximityGraph` is `⊥` and `proximityWeight` vanishes everywhere, whereas the literal unguarded
`literalProximityWeight` evaluates to `1` on every vertex pair. -/
theorem erratum_literalProximityWeight_edgeless_one :
    proximityGraph (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0) stdProximityRadius = ⊥ ∧
      (∀ i j : Fin 2,
        proximityWeight (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0)
          stdProximityRadius stdProximityScale i j = 0) ∧
      (∀ i j : Fin 2,
        literalProximityWeight (fun _ _ ↦ (0 : ℝ))
          stdProximityRadius stdProximityScale i j = 1) := by
  refine ⟨le_antisymm (proximityGraph_le _ _ _) bot_le, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact proximityWeight_of_not_adj (fun h ↦ proximityGraph_le _ _ _ h)
  · rw [literalProximityWeight_apply, ite_eq_left stdProximityRadius_pos.le]
    simp

end IntrinsicProximityConnectome

section CumulativeConnectomeAndKernels

variable {V : Type*}

/-- Finite set of admissible simple paths from `u` to `v` in `G` with `ℓ`-length at most `R_C`.
Modeled on `SimpleGraph.Path u v` so that edge backtracking and zero-length cycles cannot produce
infinitely many walks in an undirected finite simple graph. -/
noncomputable def admissiblePaths [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (u v : V) : Finset (G.Path u v) :=
  by classical exact Finset.univ.filter fun p ↦ p.1.weight ℓ ≤ R_C

/-- Definitional unfolding of `admissiblePaths`. -/
lemma admissiblePaths_def [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (u v : V) :
    admissiblePaths G ℓ R_C u v =
      (by classical exact Finset.univ.filter fun p ↦ p.1.weight ℓ ≤ R_C) := rfl

@[simp, grind =]
lemma mem_admissiblePaths_iff [Fintype V] {G : SimpleGraph V}
    {ℓ : V → V → ℝ} {R_C : ℝ} {u v : V} {p : G.Path u v} :
    p ∈ admissiblePaths G ℓ R_C u v ↔ p.1.weight ℓ ≤ R_C := by
  classical
  rw [admissiblePaths_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

/-- `admissiblePaths` is monotone in the cumulative radius `R_C`. -/
theorem admissiblePaths_mono_radius [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (u v : V) :
    admissiblePaths G ℓ R₁ u v ⊆ admissiblePaths G ℓ R₂ u v := by
  intro p hp; rw [mem_admissiblePaths_iff] at hp ⊢; exact hp.trans hR

/-- When `0 ≤ R_C`, the only admissible self-path at `u` is `SimpleGraph.Path.nil`. -/
theorem admissiblePaths_self_of_nonneg [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R_C : ℝ} (hR : 0 ≤ R_C) (u : V) :
    admissiblePaths G ℓ R_C u u = {SimpleGraph.Path.nil} := by
  ext p
  rw [mem_admissiblePaths_iff, Finset.mem_singleton]
  exact ⟨fun _ ↦ SimpleGraph.Path.loop_eq p, by rintro rfl; simpa using hR⟩

/-- When `R_C < 0`, there are no admissible self-paths at `u`. -/
theorem admissiblePaths_self_of_neg [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R_C : ℝ} (hR : R_C < 0) (u : V) :
    admissiblePaths G ℓ R_C u u = ∅ := by
  ext p; rw [mem_admissiblePaths_iff, SimpleGraph.Path.loop_eq p]; simpa using hR

/-- When `ℓ` is symmetric, path reversal preserves membership in `admissiblePaths`. -/
theorem mem_admissiblePaths_reverse_iff [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) {R_C : ℝ} {u v : V} (p : G.Path u v) :
    p.reverse ∈ admissiblePaths G ℓ R_C v u ↔ p ∈ admissiblePaths G ℓ R_C u v := by
  simp [mem_admissiblePaths_iff, SimpleGraph.Walk.weight_reverse hℓ]

/-- When `ℓ` is symmetric, path reversal gives a bijection between `admissiblePaths G ℓ R_C u v`
and `admissiblePaths G ℓ R_C v u`. -/
def admissiblePathReverseEquiv [Fintype V] (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) (u v : V) :
    admissiblePaths G ℓ R_C u v ≃ admissiblePaths G ℓ R_C v u where
  toFun p := ⟨p.1.reverse, (mem_admissiblePaths_reverse_iff hℓ p.1).mpr p.2⟩
  invFun p := ⟨p.1.reverse, (mem_admissiblePaths_reverse_iff hℓ p.1).mpr p.2⟩
  left_inv p := Subtype.ext (Subtype.ext (SimpleGraph.Walk.reverse_reverse p.1.1))
  right_inv p := Subtype.ext (Subtype.ext (SimpleGraph.Walk.reverse_reverse p.1.1))

/-- Definitional unfolding of `admissiblePathReverseEquiv`. -/
lemma admissiblePathReverseEquiv_def [Fintype V] (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) (u v : V) (p : admissiblePaths G ℓ R_C u v) :
    (admissiblePathReverseEquiv G hℓ R_C u v p).1 = p.1.reverse := rfl

@[simp, grind =]
lemma admissiblePathReverseEquiv_apply [Fintype V] (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) (u v : V) (p : admissiblePaths G ℓ R_C u v) :
    (admissiblePathReverseEquiv G hℓ R_C u v p).1 = p.1.reverse := rfl

@[simp, grind =]
lemma admissiblePathReverseEquiv_symm_apply [Fintype V] (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) (u v : V) (p : admissiblePaths G ℓ R_C v u) :
    ((admissiblePathReverseEquiv G hℓ R_C u v).symm p).1 = p.1.reverse := rfl

/-- When `ℓ` is symmetric, nonemptiness of `admissiblePaths G ℓ R_C u v` is symmetric in `u` and
`v`. -/
theorem admissiblePaths_nonempty_symm_iff [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) {R_C : ℝ} {u v : V} :
    (admissiblePaths G ℓ R_C u v).Nonempty ↔ (admissiblePaths G ℓ R_C v u).Nonempty :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, (mem_admissiblePaths_reverse_iff hℓ p).mpr hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.reverse, (mem_admissiblePaths_reverse_iff hℓ p).mpr hp⟩⟩

/-- Cumulative connectome $\mathcal{G}_{\textsc{c}}$ connecting distinct vertices `i ≠ j` joined
by an admissible simple path of `ℓ`-length at most `R_C` (symmetrized in `i` and `j`). -/
def cumulativeGraph [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ) :
    SimpleGraph V where
  Adj i j :=
    i ≠ j ∧ ((admissiblePaths G ℓ R_C i j).Nonempty ∨ (admissiblePaths G ℓ R_C j i).Nonempty)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `cumulativeGraph`. -/
lemma cumulativeGraph_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ) :
    cumulativeGraph G ℓ R_C =
      { Adj := fun i j ↦ i ≠ j ∧
          ((admissiblePaths G ℓ R_C i j).Nonempty ∨ (admissiblePaths G ℓ R_C j i).Nonempty)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma cumulativeGraph_adj [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ} {R_C : ℝ} {i j : V} :
    (cumulativeGraph G ℓ R_C).Adj i j ↔
      i ≠ j ∧ ((admissiblePaths G ℓ R_C i j).Nonempty ∨ (admissiblePaths G ℓ R_C j i).Nonempty) :=
  Iff.rfl

/-- When `ℓ` is symmetric, adjacency in `cumulativeGraph G ℓ R_C` simplifies to
`i ≠ j ∧ (admissiblePaths G ℓ R_C i j).Nonempty`. -/
theorem cumulativeGraph_adj_iff_of_symm [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) {R_C : ℝ} {i j : V} :
    (cumulativeGraph G ℓ R_C).Adj i j ↔ i ≠ j ∧ (admissiblePaths G ℓ R_C i j).Nonempty := by
  rw [cumulativeGraph_adj, admissiblePaths_nonempty_symm_iff hℓ, or_self]

/-- `cumulativeGraph` is monotone in the cumulative radius `R_C`. -/
theorem cumulativeGraph_mono_radius [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    cumulativeGraph G ℓ R₁ ≤ cumulativeGraph G ℓ R₂ := by
  intro i j hij
  rw [cumulativeGraph_adj] at hij ⊢
  exact ⟨hij.1, hij.2.imp
    (Finset.Nonempty.mono (admissiblePaths_mono_radius G ℓ hR i j))
    (Finset.Nonempty.mono (admissiblePaths_mono_radius G ℓ hR j i))⟩

/-- Any edge `(i, j)` of `G` with `ℓ i j ≤ R_C` produces an edge in `cumulativeGraph G ℓ R_C`. -/
theorem cumulativeGraph_adj_of_adj_le [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    {R_C : ℝ} {i j : V} (hij : G.Adj i j) (hℓ : ℓ i j ≤ R_C) :
    (cumulativeGraph G ℓ R_C).Adj i j := by
  refine ⟨hij.ne, Or.inl ⟨SimpleGraph.Path.singleton hij, ?_⟩⟩
  rw [mem_admissiblePaths_iff]
  simpa using hℓ

/-- Whenever `R_P ≤ R_C`, `proximityGraph G ℓ R_P` is a spanning subgraph of
`cumulativeGraph G ℓ R_C`. -/
theorem proximityGraph_le_cumulativeGraph [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R_P R_C : ℝ} (hR : R_P ≤ R_C) :
    proximityGraph G ℓ R_P ≤ cumulativeGraph G ℓ R_C :=
  fun _ _ h ↦ cumulativeGraph_adj_of_adj_le h.1 (h.2.1.trans hR)

/-- Cumulative edge weight
$w_{\textsc{c}}(i, j) = \sum_{p \in \mathcal{A}_{ij}} \ell_{\textsc{nl}}(p)$ summing the
`structuralWeightNL` lengths of all admissible simple paths from `i` to `j`. -/
noncomputable def cumulativeWeight [Fintype V] (G : SimpleGraph V) (n ℓ : V → V → ℝ)
    (R_C : ℝ) (i j : V) : ℝ :=
  ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight (structuralWeightNL G n ℓ)

/-- Definitional unfolding of `cumulativeWeight`. -/
lemma cumulativeWeight_def [Fintype V] (G : SimpleGraph V) (n ℓ : V → V → ℝ) (R_C : ℝ) :
    cumulativeWeight G n ℓ R_C =
      fun i j ↦ ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight (structuralWeightNL G n ℓ) := rfl

@[simp, grind =]
lemma cumulativeWeight_apply [Fintype V] (G : SimpleGraph V) (n ℓ : V → V → ℝ)
    (R_C : ℝ) (i j : V) :
    cumulativeWeight G n ℓ R_C i j =
      ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight (structuralWeightNL G n ℓ) := rfl

/-- On diagonal pairs `(i, i)`, `cumulativeWeight` vanishes for every threshold `R_C`. -/
lemma cumulativeWeight_self [Fintype V] (G : SimpleGraph V) (n ℓ : V → V → ℝ)
    (R_C : ℝ) (i : V) : cumulativeWeight G n ℓ R_C i i = 0 := by
  rw [cumulativeWeight_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [SimpleGraph.Path.loop_eq p]; simp

/-- `cumulativeWeight` is nonnegative whenever `n` and `ℓ` are nonnegative on edges of `G`. -/
theorem cumulativeWeight_nonneg [Fintype V] {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) (i j : V) :
    0 ≤ cumulativeWeight G n ℓ R_C i j := by
  rw [cumulativeWeight_apply]
  exact Finset.sum_nonneg fun p _ ↦
    SimpleGraph.Walk.weight_nonneg (fun _ _ _ ↦ structuralWeightNL_nonneg hn hℓ _ _) p.1

/-- `cumulativeWeight` is symmetric whenever `n` and `ℓ` are symmetric. -/
theorem cumulativeWeight_symm [Fintype V] (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) (i j : V) :
    cumulativeWeight G n ℓ R_C i j = cumulativeWeight G n ℓ R_C j i := by
  rw [cumulativeWeight_apply, cumulativeWeight_apply]
  refine Finset.sum_bij (fun p _ ↦ p.reverse) ?_ ?_ ?_ ?_
  · intro p hp; exact (mem_admissiblePaths_reverse_iff hℓ p).mpr hp
  · intro p₁ _ p₂ _ h
    exact Subtype.ext (by simpa using congrArg (fun q : G.Path j i ↦ q.reverse.1) h)
  · intro q hq
    exact ⟨q.reverse, (mem_admissiblePaths_reverse_iff hℓ q).mpr hq,
      Subtype.ext (SimpleGraph.Walk.reverse_reverse q.1)⟩
  · intro p _
    exact (SimpleGraph.Walk.weight_reverse (structuralWeightNL_symm G hn hℓ) p.1).symm

/-- `cumulativeWeight` is monotone in the cumulative radius `R_C` under nonnegative edge
weights. -/
theorem cumulativeWeight_mono_radius [Fintype V] {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (i j : V) :
    cumulativeWeight G n ℓ R₁ i j ≤ cumulativeWeight G n ℓ R₂ i j := by
  rw [cumulativeWeight_apply, cumulativeWeight_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (admissiblePaths_mono_radius G ℓ hR i j) ?_
  intro p _ _
  exact SimpleGraph.Walk.weight_nonneg (fun _ _ _ ↦ structuralWeightNL_nonneg hn hℓ _ _) p.1

/-- For any edge `(i, j)` of `G` with `ℓ i j ≤ R_C` and nonnegative `n, ℓ`, the single-edge weight
`structuralWeightNL G n ℓ i j` is bounded above by `cumulativeWeight G n ℓ R_C i j`. -/
theorem structuralWeightNL_le_cumulativeWeight [Fintype V] {G : SimpleGraph V}
    {n ℓ : V → V → ℝ} {R_C : ℝ} {i j : V} (hij : G.Adj i j) (hR : ℓ i j ≤ R_C)
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) :
    structuralWeightNL G n ℓ i j ≤ cumulativeWeight G n ℓ R_C i j := by
  rw [cumulativeWeight_apply]
  have hp_mem : SimpleGraph.Path.singleton hij ∈ admissiblePaths G ℓ R_C i j := by
    rw [mem_admissiblePaths_iff]; simpa using hR
  have hp_wt : (SimpleGraph.Path.singleton hij).1.weight (structuralWeightNL G n ℓ) =
      structuralWeightNL G n ℓ i j := by simp
  rw [← hp_wt]
  exact Finset.single_le_sum (f := fun p : G.Path i j ↦ p.1.weight (structuralWeightNL G n ℓ))
    (fun p _ ↦ SimpleGraph.Walk.weight_nonneg
      (fun _ _ _ ↦ structuralWeightNL_nonneg hn hℓ _ _) p.1) hp_mem

/-- Between distinct vertices `i ≠ j` with symmetric `ℓ` and strictly positive `n, ℓ` on edges,
adjacency in `cumulativeGraph` is equivalent to strict positivity of `cumulativeWeight`. -/
theorem cumulativeGraph_adj_iff_pos_cumulativeWeight [Fintype V] {G : SimpleGraph V}
    {n ℓ : V → V → ℝ} (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 < n x y)
    (hℓ_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < ℓ x y)
    (hℓ_symm : ∀ x y, ℓ x y = ℓ y x) {R_C : ℝ} {i j : V} (hij : i ≠ j) :
    (cumulativeGraph G ℓ R_C).Adj i j ↔ 0 < cumulativeWeight G n ℓ R_C i j := by
  rw [cumulativeGraph_adj_iff_of_symm hℓ_symm, cumulativeWeight_apply]
  constructor
  · rintro ⟨_, p, hp⟩
    have hp_pos : 0 < p.1.weight (structuralWeightNL G n ℓ) :=
      SimpleGraph.Walk.weight_pos_of_ne
        (fun _ _ h ↦ structuralWeightNL_pos_of_adj h (hn h) (hℓ_pos h)) hij p.1
    have hle : p.1.weight (structuralWeightNL G n ℓ) ≤
        ∑ q ∈ admissiblePaths G ℓ R_C i j, q.1.weight (structuralWeightNL G n ℓ) :=
      Finset.single_le_sum (f := fun q : G.Path i j ↦ q.1.weight (structuralWeightNL G n ℓ))
        (fun q _ ↦ SimpleGraph.Walk.weight_nonneg
          (fun _ _ _ ↦ structuralWeightNL_nonneg (fun _ _ h' ↦ (hn h').le)
            (fun _ _ h' ↦ (hℓ_pos h').le) _ _) q.1) hp
    exact hp_pos.trans_le hle
  · intro hpos
    refine ⟨hij, ?_⟩
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos

/-- When `n` and `ℓ` are strictly positive on edges and symmetric, `cumulativeWeight` defines a
`SimpleGraph.IsPosEdgeWeight` on `cumulativeGraph G ℓ R_C`. -/
theorem isPosEdgeWeight_cumulativeWeight [Fintype V] (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < n x y)
    (hℓ_pos : ∀ ⦃x y : V⦄, G.Adj x y → 0 < ℓ x y)
    (hn_symm : ∀ x y, n x y = n y x) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x) (R_C : ℝ) :
    (cumulativeGraph G ℓ R_C).IsPosEdgeWeight (cumulativeWeight G n ℓ R_C) := by
  refine ⟨fun x y hxy ↦ ?_, cumulativeWeight_symm G hn_symm hℓ_symm R_C⟩
  exact (cumulativeGraph_adj_iff_pos_cumulativeWeight hn_pos hℓ_pos hℓ_symm hxy.ne).mp hxy

/-- Reachability set $\mathcal{M}(i)$ of vertices `j` joined to `i` by at least one admissible
simple path of `ℓ`-length at most `R_C`. -/
noncomputable def reachableVertices [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i : V) : Finset V :=
  by classical exact Finset.univ.filter fun j ↦ (admissiblePaths G ℓ R_C i j).Nonempty

/-- Definitional unfolding of `reachableVertices`. -/
lemma reachableVertices_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ) (i : V) :
    reachableVertices G ℓ R_C i =
      (by classical exact Finset.univ.filter fun j ↦ (admissiblePaths G ℓ R_C i j).Nonempty) :=
  rfl

@[simp, grind =]
lemma mem_reachableVertices_iff [Fintype V] {G : SimpleGraph V}
    {ℓ : V → V → ℝ} {R_C : ℝ} {i j : V} :
    j ∈ reachableVertices G ℓ R_C i ↔ (admissiblePaths G ℓ R_C i j).Nonempty := by
  rw [reachableVertices_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ j)

/-- Whenever `0 ≤ R_C`, every vertex `i` belongs to its own reachability set $\mathcal{M}(i)$. -/
theorem self_mem_reachableVertices [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R_C : ℝ} (hR : 0 ≤ R_C) (i : V) :
    i ∈ reachableVertices G ℓ R_C i := by
  rw [mem_reachableVertices_iff, admissiblePaths_self_of_nonneg G ℓ hR i]
  exact Finset.singleton_nonempty _

/-- `reachableVertices` is monotone in the cumulative radius `R_C`. -/
theorem reachableVertices_mono_radius [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (i : V) :
    reachableVertices G ℓ R₁ i ⊆ reachableVertices G ℓ R₂ i := by
  intro j hj; rw [mem_reachableVertices_iff] at hj ⊢
  exact hj.mono (admissiblePaths_mono_radius G ℓ hR i j)

/-- Cumulative connectivity $d_i = \sum_{j \in \mathcal{M}(i)} \sum_{p \in \mathcal{A}_{ij}}
\ell_{\textsc{l}}(p)$ of vertex `i`. -/
noncomputable def cumulativeConnectivity [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i : V) : ℝ :=
  ∑ j ∈ reachableVertices G ℓ R_C i, ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ

/-- Definitional unfolding of `cumulativeConnectivity`. -/
lemma cumulativeConnectivity_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ) :
    cumulativeConnectivity G ℓ R_C =
      fun i ↦ ∑ j ∈ reachableVertices G ℓ R_C i,
        ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ := rfl

@[simp, grind =]
lemma cumulativeConnectivity_apply [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i : V) :
    cumulativeConnectivity G ℓ R_C i =
      ∑ j ∈ reachableVertices G ℓ R_C i, ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ := rfl

/-- `cumulativeConnectivity` equals the full sum over `Finset.univ`, since unreachable targets
have empty `admissiblePaths` finset. -/
theorem cumulativeConnectivity_eq_sum_univ [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i : V) :
    cumulativeConnectivity G ℓ R_C i =
      ∑ j : V, ∑ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ := by
  rw [cumulativeConnectivity_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_reachableVertices_iff, Finset.not_nonempty_iff_eq_empty] at hj
  simp [hj]

/-- `cumulativeConnectivity` is nonnegative when `ℓ` is nonnegative on edges of `G`. -/
theorem cumulativeConnectivity_nonneg [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) (i : V) :
    0 ≤ cumulativeConnectivity G ℓ R_C i := by
  rw [cumulativeConnectivity_apply]
  exact Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun p _ ↦ SimpleGraph.Walk.weight_nonneg hℓ p.1

/-- `cumulativeConnectivity` is monotone in the cumulative radius `R_C` when `ℓ` is nonnegative on
edges of `G`. -/
theorem cumulativeConnectivity_mono_radius [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (i : V) :
    cumulativeConnectivity G ℓ R₁ i ≤ cumulativeConnectivity G ℓ R₂ i := by
  rw [cumulativeConnectivity_eq_sum_univ, cumulativeConnectivity_eq_sum_univ]
  exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (admissiblePaths_mono_radius G ℓ hR i j) fun p _ _ ↦ SimpleGraph.Walk.weight_nonneg hℓ p.1

/-- Cumulative convolution kernel $k_\tau(i) = \exp(-d_i^2 / \delta_{\textsc{k}})$ built from
the cumulative connectivity `cumulativeConnectivity G ℓ R_C i`. -/
noncomputable def cumulativeKernel [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δ_K : ℝ) (i : V) : ℝ :=
  Real.exp (-((cumulativeConnectivity G ℓ R_C i) ^ 2 / δ_K))

/-- Definitional unfolding of `cumulativeKernel`. -/
lemma cumulativeKernel_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C δ_K : ℝ) :
    cumulativeKernel G ℓ R_C δ_K =
      fun i ↦ Real.exp (-((cumulativeConnectivity G ℓ R_C i) ^ 2 / δ_K)) := rfl

@[simp, grind =]
lemma cumulativeKernel_apply [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δ_K : ℝ) (i : V) :
    cumulativeKernel G ℓ R_C δ_K i =
      Real.exp (-((cumulativeConnectivity G ℓ R_C i) ^ 2 / δ_K)) := rfl

/-- `cumulativeKernel` is everywhere strictly positive. -/
theorem cumulativeKernel_pos [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δ_K : ℝ) (i : V) :
    0 < cumulativeKernel G ℓ R_C δ_K i := by
  rw [cumulativeKernel_apply]; exact Real.exp_pos _

/-- When `0 < δ_K`, `cumulativeKernel` is bounded above by `1`. -/
theorem cumulativeKernel_le_one [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C : ℝ) {δ_K : ℝ} (hδ : 0 < δ_K) (i : V) :
    cumulativeKernel G ℓ R_C δ_K i ≤ 1 := by
  rw [cumulativeKernel_apply, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (sq_nonneg _) hδ.le

/-- Vertices with larger cumulative connectivity receive smaller `cumulativeKernel` values when
`0 < δ_K` and `ℓ` is nonnegative on edges. -/
theorem cumulativeKernel_antitone_of_le [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R_C δ_K : ℝ} (hδ : 0 < δ_K) {i j : V}
    (hij : cumulativeConnectivity G ℓ R_C i ≤ cumulativeConnectivity G ℓ R_C j) :
    cumulativeKernel G ℓ R_C δ_K j ≤ cumulativeKernel G ℓ R_C δ_K i := by
  rw [cumulativeKernel_apply, cumulativeKernel_apply, Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right
    (sq_le_sq' (by linarith [cumulativeConnectivity_nonneg hℓ R_C i]) hij) hδ.le

/-- Vertices with strictly larger cumulative connectivity receive strictly smaller
`cumulativeKernel` values when `0 < δ_K` and `ℓ` is nonnegative on edges. -/
theorem cumulativeKernel_strictAnti_of_lt [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R_C δ_K : ℝ} (hδ : 0 < δ_K) {i j : V}
    (hij : cumulativeConnectivity G ℓ R_C i < cumulativeConnectivity G ℓ R_C j) :
    cumulativeKernel G ℓ R_C δ_K j < cumulativeKernel G ℓ R_C δ_K i := by
  rw [cumulativeKernel_apply, cumulativeKernel_apply, Real.exp_lt_exp, neg_lt_neg_iff]
  refine div_lt_div_of_pos_right ?_ hδ
  have hi : 0 ≤ cumulativeConnectivity G ℓ R_C i := cumulativeConnectivity_nonneg hℓ R_C i
  nlinarith

/-- Shortest admissible path length $\ell^{\textsc{sp}}_{ij}$ between `i` and `j` over
`admissiblePaths G ℓ R_C i j` (defaults to `0` by `sInf ∅ = 0` when no admissible path exists). -/
noncomputable def shortestAdmissibleDist [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i j : V) : ℝ :=
  sInf {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ = r}

/-- Definitional unfolding of `shortestAdmissibleDist`. -/
lemma shortestAdmissibleDist_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ) :
    shortestAdmissibleDist G ℓ R_C =
      fun i j ↦ sInf {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ = r} := rfl

@[simp, grind =]
lemma shortestAdmissibleDist_apply [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) (i j : V) :
    shortestAdmissibleDist G ℓ R_C i j =
      sInf {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ = r} := rfl

/-- `shortestAdmissibleDist` is nonnegative whenever `ℓ` is nonnegative on edges of `G`. -/
theorem shortestAdmissibleDist_nonneg [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) (i j : V) :
    0 ≤ shortestAdmissibleDist G ℓ R_C i j := by
  rw [shortestAdmissibleDist_apply]
  exact Real.sInf_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ SimpleGraph.Walk.weight_nonneg hℓ p.1

/-- `shortestAdmissibleDist` is at most the `ℓ`-weight of any admissible path from `i` to `j`. -/
theorem shortestAdmissibleDist_le_weight [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R_C : ℝ} {i j : V} {p : G.Path i j}
    (hp : p ∈ admissiblePaths G ℓ R_C i j) :
    shortestAdmissibleDist G ℓ R_C i j ≤ p.1.weight ℓ := by
  rw [shortestAdmissibleDist_apply]
  refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
  rintro _ ⟨q, _, rfl⟩
  exact SimpleGraph.Walk.weight_nonneg hℓ q.1

/-- Whenever `admissiblePaths G ℓ R_C i j` is nonempty, `shortestAdmissibleDist` is attained by
some admissible simple path. -/
theorem exists_admissiblePath_weight_eq_shortestAdmissibleDist [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) {R_C : ℝ} {i j : V} (hne : (admissiblePaths G ℓ R_C i j).Nonempty) :
    ∃ p ∈ admissiblePaths G ℓ R_C i j,
      p.1.weight ℓ = shortestAdmissibleDist G ℓ R_C i j := by
  let S : Finset ℝ := (admissiblePaths G ℓ R_C i j).image fun p ↦ p.1.weight ℓ
  have hS_ne : S.Nonempty := hne.image _
  have hmem : S.min' hS_ne ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hmem
  refine ⟨p, hp, ?_⟩
  rw [hp_eq, shortestAdmissibleDist_apply]
  have hset : {r : ℝ | ∃ q ∈ admissiblePaths G ℓ R_C i j, q.1.weight ℓ = r} = (S : Set ℝ) := by
    ext r; simp [S]
  rw [hset]
  exact le_antisymm
    (le_csInf (Finset.coe_nonempty.mpr hS_ne) fun r hr ↦ S.min'_le r (Finset.mem_coe.mp hr))
    (csInf_le S.bddBelow (Finset.mem_coe.mpr hmem))

/-- Whenever an admissible path exists from `i` to `j`, `G.weightedDist ℓ i j` is bounded above
by `shortestAdmissibleDist G ℓ R_C i j`. -/
theorem weightedDist_le_shortestAdmissibleDist [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) {R_C : ℝ} {i j : V}
    (hne : (admissiblePaths G ℓ R_C i j).Nonempty) :
    G.weightedDist ℓ i j ≤ shortestAdmissibleDist G ℓ R_C i j := by
  obtain ⟨p, _, hp_eq⟩ := exists_admissiblePath_weight_eq_shortestAdmissibleDist G ℓ hne
  rw [← hp_eq]
  exact SimpleGraph.weightedDist_le_weight hℓ p.1

/-- On diagonal pairs `(i, i)`, `shortestAdmissibleDist` vanishes for every radius `R_C`. -/
theorem shortestAdmissibleDist_self [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C : ℝ) (i : V) :
    shortestAdmissibleDist G ℓ R_C i i = 0 := by
  rw [shortestAdmissibleDist_apply]
  have hsub : {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i i, p.1.weight ℓ = r} ⊆ {0} := by
    rintro r ⟨p, _, rfl⟩; rw [SimpleGraph.Path.loop_eq p]; simp
  by_cases hne : {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i i, p.1.weight ℓ = r}.Nonempty
  · have hzero : {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i i, p.1.weight ℓ = r} = {0} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (by
        obtain ⟨r, hr⟩ := hne; rwa [← Set.mem_singleton_iff.mp (hsub hr)]))
    rw [hzero, csInf_singleton]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, Real.sInf_empty]

/-- Guarded shortest-path kernel
$k_\tau^{\textsc{sp}}(i) = \sum_{j \in \mathcal{M}(i)} \exp(-\ell^{\textsc{sp}}_{ij} /
\tilde{\delta}_{\textsc{k}})$ summing only over vertices reachable via admissible paths. -/
noncomputable def shortestPathKernel [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δtilde : ℝ) (i : V) : ℝ :=
  ∑ j ∈ reachableVertices G ℓ R_C i,
    Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde))

/-- Definitional unfolding of `shortestPathKernel`. -/
lemma shortestPathKernel_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) :
    shortestPathKernel G ℓ R_C δtilde =
      fun i ↦ ∑ j ∈ reachableVertices G ℓ R_C i,
        Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)) := rfl

@[simp, grind =]
lemma shortestPathKernel_apply [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) (i : V) :
    shortestPathKernel G ℓ R_C δtilde i =
      ∑ j ∈ reachableVertices G ℓ R_C i,
        Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)) := rfl

/-- When `0 ≤ R_C`, `shortestPathKernel` is at least `1` (the `j = i` contribution). -/
theorem one_le_shortestPathKernel [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    {R_C : ℝ} (hR : 0 ≤ R_C) (δtilde : ℝ) (i : V) :
    1 ≤ shortestPathKernel G ℓ R_C δtilde i := by
  rw [shortestPathKernel_apply]
  have hii : i ∈ reachableVertices G ℓ R_C i := self_mem_reachableVertices G ℓ hR i
  have hterm : Real.exp (-(shortestAdmissibleDist G ℓ R_C i i / δtilde)) = 1 := by
    rw [shortestAdmissibleDist_self]; simp
  rw [← hterm]
  exact Finset.single_le_sum
    (f := fun j : V ↦ Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)))
    (fun j _ ↦ (Real.exp_pos _).le) hii

/-- When `ℓ` is nonnegative on edges and `0 < δtilde`, `shortestPathKernel` is bounded above by
`(reachableVertices G ℓ R_C i).card`. -/
theorem shortestPathKernel_le_card [Fintype V] {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) {δtilde : ℝ} (hδ : 0 < δtilde)
    (i : V) :
    shortestPathKernel G ℓ R_C δtilde i ≤ (reachableVertices G ℓ R_C i).card := by
  rw [shortestPathKernel_apply]
  calc
    ∑ j ∈ reachableVertices G ℓ R_C i,
        Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde))
      ≤ ∑ _j ∈ reachableVertices G ℓ R_C i, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Real.exp_le_one_iff, neg_nonpos]
        exact div_nonneg (shortestAdmissibleDist_nonneg hℓ R_C i j) hδ.le
    _ = (reachableVertices G ℓ R_C i).card := by simp

/-- Unguarded shortest-path kernel summing over all vertices `j : V` rather than restricting to
`reachableVertices G ℓ R_C i`. -/
noncomputable def literalShortestPathKernel [Fintype V] (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δtilde : ℝ) (i : V) : ℝ :=
  ∑ j : V, Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde))

/-- Definitional unfolding of `literalShortestPathKernel`. -/
lemma literalShortestPathKernel_def [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) :
    literalShortestPathKernel G ℓ R_C δtilde =
      fun i ↦ ∑ j : V, Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)) := rfl

@[simp, grind =]
lemma literalShortestPathKernel_apply [Fintype V] (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) (i : V) :
    literalShortestPathKernel G ℓ R_C δtilde i =
      ∑ j : V, Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)) := rfl

/-- **Shortest-path kernel guard theorem**: because Lean's `sInf ∅ = 0`, summing
`Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde))` over all `j : V` inflates the
kernel by exactly the count `Fintype.card V - (reachableVertices G ℓ R_C i).card` of
unreachable vertices. -/
theorem erratum_literalShortestPathKernel_unreachable_inflation [Fintype V]
    (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C δtilde : ℝ) (i : V) :
    literalShortestPathKernel G ℓ R_C δtilde i =
      shortestPathKernel G ℓ R_C δtilde i +
        ((Fintype.card V - (reachableVertices G ℓ R_C i).card : ℕ) : ℝ) := by
  classical
  rw [literalShortestPathKernel_apply, shortestPathKernel_apply,
    ← Finset.sum_sdiff (Finset.subset_univ (reachableVertices G ℓ R_C i)), add_comm]
  congr 1
  have hsum :
      ∑ j ∈ Finset.univ \ reachableVertices G ℓ R_C i,
          Real.exp (-(shortestAdmissibleDist G ℓ R_C i j / δtilde)) =
        ∑ _j ∈ Finset.univ \ reachableVertices G ℓ R_C i, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_not : j ∉ reachableVertices G ℓ R_C i := (Finset.mem_sdiff.mp hj).2
    rw [mem_reachableVertices_iff, Finset.not_nonempty_iff_eq_empty] at hj_not
    have hdist0 : shortestAdmissibleDist G ℓ R_C i j = 0 := by
      rw [shortestAdmissibleDist_apply]
      have hemp : {r : ℝ | ∃ p ∈ admissiblePaths G ℓ R_C i j, p.1.weight ℓ = r} = ∅ := by
        ext r; simp [hj_not]
      rw [hemp, Real.sInf_empty]
    rw [hdist0]; simp
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl]

/-- Concrete separation for the shortest-path kernel reachability guard: on
`(⊥ : SimpleGraph (Fin 2))` with benchmark parameters `stdCumulativeRadius` and
`stdSPKernelScale`, `shortestPathKernel` equals `1` whereas `literalShortestPathKernel` equals
`2`. -/
theorem erratum_literalShortestPathKernel_edgeless_inflation :
    shortestPathKernel (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0)
        stdCumulativeRadius stdSPKernelScale 0 = 1 ∧
      literalShortestPathKernel (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0)
        stdCumulativeRadius stdSPKernelScale 0 = 2 := by
  have hreach : reachableVertices (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0)
      stdCumulativeRadius 0 = {0} := by
    ext j
    rw [mem_reachableVertices_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨p, _⟩
      cases hw : p.1 with
      | nil => rfl
      | cons hadj _ => cases hadj
    · rintro rfl
      rw [admissiblePaths_self_of_nonneg _ _ stdCumulativeRadius_pos.le]
      exact Finset.singleton_nonempty _
  have hsp : shortestPathKernel (⊥ : SimpleGraph (Fin 2)) (fun _ _ ↦ 0)
      stdCumulativeRadius stdSPKernelScale 0 = 1 := by
    rw [shortestPathKernel_apply, hreach, Finset.sum_singleton, shortestAdmissibleDist_self]
    simp
  refine ⟨hsp, ?_⟩
  rw [erratum_literalShortestPathKernel_unreachable_inflation, hsp, hreach]
  norm_num

end CumulativeConnectomeAndKernels

section Path3Witness

/-- Three-node path graph `0 — 1 — 2` on `Fin 3` with edges `0 ~ 1` and `1 ~ 2` and no direct
edge `0 ~ 2`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  loopless := ⟨by rintro i (⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩) <;> omega⟩

/-- Definitional unfolding of `path3Graph`. -/
lemma path3Graph_def :
    path3Graph =
      { Adj := fun i j : Fin 3 ↦
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro i (⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h1, h2⟩ | ⟨h2, h1⟩) <;> omega⟩ } := rfl

@[simp, grind =]
lemma path3Graph_adj (i j : Fin 3) :
    path3Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

/-- Decidable adjacency instance for `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- Symmetric fiber lengths on `path3Graph`: $\ell_{01} = 10$, $\ell_{12} = 15$, and `0`
elsewhere. -/
def path3Length (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
  else 0

/-- Definitional unfolding of `path3Length`. -/
lemma path3Length_def :
    path3Length = fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
      else 0 := rfl

@[simp, grind =]
lemma path3Length_apply (i j : Fin 3) :
    path3Length i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 10
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
      else 0 := rfl

/-- `path3Length` is symmetric. -/
lemma path3Length_symm (i j : Fin 3) : path3Length i j = path3Length j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `path3Length` is strictly positive on every edge of `path3Graph`. -/
lemma path3Length_pos_of_adj {i j : Fin 3} (h : path3Graph.Adj i j) :
    0 < path3Length i j := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Symmetric fiber counts on `path3Graph`: $n_{01} = 20$, $n_{12} = 15$, and `0` elsewhere. -/
def path3Fibers (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 20
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
  else 0

/-- Definitional unfolding of `path3Fibers`. -/
lemma path3Fibers_def :
    path3Fibers = fun i j : Fin 3 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 20
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
      else 0 := rfl

@[simp, grind =]
lemma path3Fibers_apply (i j : Fin 3) :
    path3Fibers i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 20
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 15
      else 0 := rfl

/-- `path3Fibers` is symmetric. -/
lemma path3Fibers_symm (i j : Fin 3) : path3Fibers i j = path3Fibers j i := by
  fin_cases i <;> fin_cases j <;> simp

/-- `path3Fibers` is strictly positive on every edge of `path3Graph`. -/
lemma path3Fibers_pos_of_adj {i j : Fin 3} (h : path3Graph.Adj i j) :
    0 < path3Fibers i j := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Unique simple path `0 — 1 — 2` in `path3Graph`. -/
def path3PathZeroTwo : path3Graph.Path 0 2 :=
  ⟨SimpleGraph.Walk.cons (show path3Graph.Adj 0 1 by simp)
    (SimpleGraph.Walk.cons (show path3Graph.Adj 1 2 by simp) SimpleGraph.Walk.nil), by
    simp [SimpleGraph.Walk.isPath_def]⟩

/-- Definitional unfolding of `path3PathZeroTwo`. -/
lemma path3PathZeroTwo_def :
    path3PathZeroTwo.1 =
      SimpleGraph.Walk.cons (show path3Graph.Adj 0 1 by simp)
        (SimpleGraph.Walk.cons (show path3Graph.Adj 1 2 by simp) SimpleGraph.Walk.nil) := rfl

/-- Unique simple path `0 — 1` in `path3Graph`. -/
def path3PathZeroOne : path3Graph.Path 0 1 :=
  SimpleGraph.Path.singleton (show path3Graph.Adj 0 1 by simp)

/-- Definitional unfolding of `path3PathZeroOne`. -/
lemma path3PathZeroOne_def :
    path3PathZeroOne = SimpleGraph.Path.singleton (show path3Graph.Adj 0 1 by simp) := rfl

/-- Unique simple path `1 — 2` in `path3Graph`. -/
def path3PathOneTwo : path3Graph.Path 1 2 :=
  SimpleGraph.Path.singleton (show path3Graph.Adj 1 2 by simp)

/-- Definitional unfolding of `path3PathOneTwo`. -/
lemma path3PathOneTwo_def :
    path3PathOneTwo = SimpleGraph.Path.singleton (show path3Graph.Adj 1 2 by simp) := rfl

private lemma path3Graph_path_zero_one_eq (p : path3Graph.Path 0 1) :
    p = path3PathZeroOne := by
  obtain ⟨w, hw⟩ := p
  cases w with
  | @cons _ v _ hadj q =>
    have hv : v = 1 := by rw [path3Graph_adj] at hadj; fin_cases v <;> simp_all
    subst hv
    have hnil : q.Nil :=
      SimpleGraph.Walk.isPath_iff_nil.mp ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hw).1
    cases hnil; rfl

private lemma path3Graph_path_one_two_eq (p : path3Graph.Path 1 2) :
    p = path3PathOneTwo := by
  obtain ⟨w, hw⟩ := p
  cases w with
  | @cons _ v _ hadj q =>
    rw [path3Graph_adj] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩
    · simp at h1
    · have h1_notMem : (1 : Fin 3) ∉ q.support :=
        ((SimpleGraph.Walk.cons_isPath_iff (by simp) q).mp hw).2
      cases q with
      | @cons _ u _ hadj' q' =>
        have hu : u = 1 := by rw [path3Graph_adj] at hadj'; fin_cases u <;> simp_all
        subst hu
        exact absurd (List.mem_cons_of_mem 0 (SimpleGraph.Walk.start_mem_support q')) h1_notMem
    · have hnil : q.Nil :=
        SimpleGraph.Walk.isPath_iff_nil.mp ((SimpleGraph.Walk.cons_isPath_iff (by simp) q).mp hw).1
      cases hnil; rfl
    · simp at h2

private lemma path3Graph_path_zero_two_eq (p : path3Graph.Path 0 2) :
    p = path3PathZeroTwo := by
  obtain ⟨w, hw⟩ := p
  cases w with
  | @cons _ v _ hadj q =>
    have hv : v = 1 := by rw [path3Graph_adj] at hadj; fin_cases v <;> simp_all
    subst hv
    have hq_path : q.IsPath := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hw).1
    have h0_notMem : (0 : Fin 3) ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj q).mp hw).2
    cases q with
    | @cons _ u _ hadj' q' =>
      rw [path3Graph_adj] at hadj'
      rcases hadj' with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩
      · simp at h1
      · exact absurd (List.mem_cons_of_mem 1 (SimpleGraph.Walk.start_mem_support q')) h0_notMem
      · have hnil : q'.Nil := SimpleGraph.Walk.isPath_iff_nil.mp
          ((SimpleGraph.Walk.cons_isPath_iff (by simp) q').mp hq_path).1
        cases hnil; rfl
      · simp at h2

private lemma admissiblePaths_path3_zero_zero :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 0 0 =
      {SimpleGraph.Path.nil} :=
  admissiblePaths_self_of_nonneg path3Graph path3Length stdCumulativeRadius_pos.le 0

private lemma admissiblePaths_path3_zero_one :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 0 1 = {path3PathZeroOne} := by
  ext p
  rw [mem_admissiblePaths_iff, Finset.mem_singleton]
  rcases path3Graph_path_zero_one_eq p with rfl
  rw [iff_true_right rfl, path3PathZeroOne_def, stdCumulativeRadius_def]
  simp
  norm_num

private lemma admissiblePaths_path3_zero_two :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 0 2 = {path3PathZeroTwo} := by
  ext p
  rw [mem_admissiblePaths_iff, Finset.mem_singleton]
  rcases path3Graph_path_zero_two_eq p with rfl
  rw [iff_true_right rfl, path3PathZeroTwo_def, stdCumulativeRadius_def]
  simp
  norm_num

private lemma admissiblePaths_path3_one_zero :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 1 0 =
      {path3PathZeroOne.reverse} := by
  ext p
  rw [mem_admissiblePaths_iff, Finset.mem_singleton]
  have hp_eq : p = path3PathZeroOne.reverse := by
    have hrev : p.reverse = path3PathZeroOne := path3Graph_path_zero_one_eq p.reverse
    exact Subtype.ext (by
      simpa [SimpleGraph.Path.reverse, SimpleGraph.Walk.reverse_reverse] using
        congrArg (fun q : path3Graph.Path 0 1 ↦ q.1.reverse) hrev)
  rcases hp_eq with rfl
  rw [iff_true_right rfl, ← mem_admissiblePaths_iff,
    mem_admissiblePaths_reverse_iff path3Length_symm, admissiblePaths_path3_zero_one]
  exact Finset.mem_singleton_self _

private lemma admissiblePaths_path3_one_one :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 1 1 =
      {SimpleGraph.Path.nil} :=
  admissiblePaths_self_of_nonneg path3Graph path3Length stdCumulativeRadius_pos.le 1

private lemma admissiblePaths_path3_one_two :
    admissiblePaths path3Graph path3Length stdCumulativeRadius 1 2 = {path3PathOneTwo} := by
  ext p
  rw [mem_admissiblePaths_iff, Finset.mem_singleton]
  rcases path3Graph_path_one_two_eq p with rfl
  rw [iff_true_right rfl, path3PathOneTwo_def, stdCumulativeRadius_def]
  simp
  norm_num

/-- Vertices `0` and `2` are not adjacent in the structural graph `path3Graph`. -/
theorem not_path3Graph_adj_zero_two : ¬ path3Graph.Adj 0 2 := by decide

/-- Vertices `0` and `2` are not adjacent in the intrinsic proximity connectome of `path3Graph`
at threshold `stdProximityRadius`. -/
theorem not_proximityGraph_path3Graph_adj_zero_two :
    ¬ (proximityGraph path3Graph path3Length stdProximityRadius).Adj 0 2 :=
  fun h ↦ not_path3Graph_adj_zero_two (proximityGraph_le _ _ _ h)

/-- Vertices `0` and `2` ARE adjacent in the cumulative connectome of `path3Graph` at threshold
`stdCumulativeRadius`. -/
theorem cumulativeGraph_path3Graph_adj_zero_two :
    (cumulativeGraph path3Graph path3Length stdCumulativeRadius).Adj 0 2 := by
  rw [cumulativeGraph_adj]
  refine ⟨by decide, Or.inl ?_⟩
  rw [admissiblePaths_path3_zero_two]
  exact Finset.singleton_nonempty _

/-- Exact cumulative weight between `0` and `2` in `path3Graph`: the unique admissible path
`0 — 1 — 2` has `w_NL` weight `20 / 10 + 15 / 15 = 3`. -/
theorem cumulativeWeight_path3Graph_zero_two :
    cumulativeWeight path3Graph path3Fibers path3Length stdCumulativeRadius 0 2 = 3 := by
  rw [cumulativeWeight_apply, admissiblePaths_path3_zero_two, Finset.sum_singleton,
    path3PathZeroTwo_def]
  simp only [SimpleGraph.Walk.weight_cons, SimpleGraph.Walk.weight_nil, add_zero]
  rw [structuralWeightNL_of_adj (by simp), structuralWeightNL_of_adj (by simp)]
  simp only [path3Fibers_apply, path3Length_apply]
  norm_num

/-- Lower bound `3 ≤ cumulativeWeight path3Graph path3Fibers path3Length stdCumulativeRadius 0 2`
witnessing nontrivial multi-hop accumulation across non-adjacent vertices `0` and `2`. -/
theorem three_le_cumulativeWeight_path3Graph_zero_two :
    3 ≤ cumulativeWeight path3Graph path3Fibers path3Length stdCumulativeRadius 0 2 := by
  rw [cumulativeWeight_path3Graph_zero_two]

/-- Exact shortest admissible path length between `0` and `2` in `path3Graph`:
`shortestAdmissibleDist path3Graph path3Length stdCumulativeRadius 0 2 = 25`. -/
theorem shortestAdmissibleDist_path3Graph_zero_two :
    shortestAdmissibleDist path3Graph path3Length stdCumulativeRadius 0 2 = 25 := by
  rw [shortestAdmissibleDist_apply, admissiblePaths_path3_zero_two]
  have hset :
      {r : ℝ | ∃ p ∈ ({path3PathZeroTwo} : Finset (path3Graph.Path 0 2)),
        p.1.weight path3Length = r} = {path3PathZeroTwo.1.weight path3Length} := by
    ext r; simp [eq_comm]
  rw [hset, csInf_singleton, path3PathZeroTwo_def]
  simp; norm_num

/-- Exact cumulative connectivity at endpoint `0` in `path3Graph`: `d_0 = 0 + 10 + 25 = 35`. -/
theorem cumulativeConnectivity_path3Graph_zero :
    cumulativeConnectivity path3Graph path3Length stdCumulativeRadius 0 = 35 := by
  rw [cumulativeConnectivity_eq_sum_univ, Fin.sum_univ_three,
    admissiblePaths_path3_zero_zero, admissiblePaths_path3_zero_one,
    admissiblePaths_path3_zero_two]
  simp [path3PathZeroOne_def, path3PathZeroTwo_def]
  norm_num

/-- Exact cumulative connectivity at hub `1` in `path3Graph`: `d_1 = 10 + 0 + 15 = 25`. -/
theorem cumulativeConnectivity_path3Graph_one :
    cumulativeConnectivity path3Graph path3Length stdCumulativeRadius 1 = 25 := by
  rw [cumulativeConnectivity_eq_sum_univ, Fin.sum_univ_three,
    admissiblePaths_path3_one_zero, admissiblePaths_path3_one_one,
    admissiblePaths_path3_one_two]
  simp [path3PathZeroOne_def, path3PathOneTwo_def]
  norm_num

/-- Non-degeneracy of the cumulative kernel on `path3Graph` with benchmark parameters:
`0 < k_τ(0) < k_τ(1) ≤ 1`. -/
theorem cumulativeKernel_path3Graph_zero_lt_one :
    0 < cumulativeKernel path3Graph path3Length stdCumulativeRadius stdKernelScale 0 ∧
      cumulativeKernel path3Graph path3Length stdCumulativeRadius stdKernelScale 0 <
        cumulativeKernel path3Graph path3Length stdCumulativeRadius stdKernelScale 1 ∧
      cumulativeKernel path3Graph path3Length stdCumulativeRadius stdKernelScale 1 ≤ 1 := by
  refine ⟨cumulativeKernel_pos _ _ _ _ 0, ?_, cumulativeKernel_le_one _ _ _ stdKernelScale_pos 1⟩
  refine cumulativeKernel_strictAnti_of_lt (fun _ _ h ↦ (path3Length_pos_of_adj h).le)
    stdKernelScale_pos ?_
  rw [cumulativeConnectivity_path3Graph_one, cumulativeConnectivity_path3Graph_zero]
  norm_num

/-- Bounds and exact reachability for `shortestPathKernel` on `path3Graph` at vertex `0`:
`1 ≤ k_τ^{sp}(0) ≤ 3`, and `literalShortestPathKernel` agrees with `shortestPathKernel` when all
three vertices are reachable. -/
theorem shortestPathKernel_path3Graph_zero_bounds :
    1 ≤ shortestPathKernel path3Graph path3Length stdCumulativeRadius stdSPKernelScale 0 ∧
      shortestPathKernel path3Graph path3Length stdCumulativeRadius stdSPKernelScale 0 ≤ 3 ∧
      literalShortestPathKernel path3Graph path3Length stdCumulativeRadius stdSPKernelScale 0 =
        shortestPathKernel path3Graph path3Length stdCumulativeRadius stdSPKernelScale 0 := by
  have hreach : reachableVertices path3Graph path3Length stdCumulativeRadius 0 = Finset.univ := by
    ext j
    simp only [mem_reachableVertices_iff, Finset.mem_univ, iff_true]
    fin_cases j <;> dsimp
    · rw [admissiblePaths_path3_zero_zero]; exact Finset.singleton_nonempty _
    · rw [admissiblePaths_path3_zero_one]; exact Finset.singleton_nonempty _
    · rw [admissiblePaths_path3_zero_two]; exact Finset.singleton_nonempty _
  refine ⟨one_le_shortestPathKernel _ _ stdCumulativeRadius_pos.le _ 0, ?_, ?_⟩
  · simpa [hreach] using
      shortestPathKernel_le_card (fun _ _ h ↦ (path3Length_pos_of_adj h).le)
        stdCumulativeRadius stdSPKernelScale_pos 0
  · rw [erratum_literalShortestPathKernel_unreachable_inflation, hreach]; simp

/-- Positivity and symmetry of the structural weight matrix and proximity weights on
`path3Graph`. -/
theorem path3_structural_matrix_witness :
    (weightMatrix (structuralWeightNL path3Graph path3Fibers path3Length)).IsSymm ∧
      (∀ i j : Fin 3,
        0 ≤ weightMatrix (structuralWeightNL path3Graph path3Fibers path3Length) i j) ∧
      (proximityGraph path3Graph path3Length stdProximityRadius).IsPosEdgeWeight
        (proximityWeight path3Graph path3Length stdProximityRadius stdProximityScale) := by
  refine ⟨isSymm_weightMatrix_iff.mpr
      (structuralWeightNL_symm path3Graph path3Fibers_symm path3Length_symm),
    fun i j ↦ weightMatrix_nonneg (fun x y ↦ structuralWeightNL_nonneg
      (fun _ _ h ↦ (path3Fibers_pos_of_adj h).le)
      (fun _ _ h ↦ (path3Length_pos_of_adj h).le) x y) i j,
    isPosEdgeWeight_proximityWeight path3Graph path3Length_symm
      stdProximityRadius stdProximityScale⟩

end Path3Witness

end Papers.arxiv_2603_18755
