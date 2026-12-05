module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.StarContractionPaths
public import TauCeti.Combinatorics.Graph.LineGraph

import PaperLib.Combinatorics.EdgeColoring.MultigraphPrecoloring
import Papers.arxiv_2609_07949.LeafBinPacking

/-!
# 10-Color Bin Completion via Multigraph Precoloring Extension

This module formalizes the 10-color bin-completion lemma (`lem:bin-completion`) and its
specialization proof (`sec:specialization`) via the multigraph edge-precoloring extension theorem
of Edwards, Girão, van den Heuvel, Kang, Puleo, and Sereni (2018), all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2609_07949.localPathsOn`, `Papers.arxiv_2609_07949.crossingPathsOn`:
  local and crossing path collections relative to an arbitrary leaf subset `L : Finset V`.
- `Papers.arxiv_2609_07949.binCompletionGraph`,
  `Papers.arxiv_2609_07949.binCompletionGraphSeparate`,
  `Papers.arxiv_2609_07949.binCompletionGraphCommon`: the bin-completion multigraphs in
  cases (a) (separate crossing leaves) and (b) (one common crossing vertex), together with
  `Papers.arxiv_2609_07949.binCompletionGraph_lineGraph_degree_le_ten` (`degree ≤ 10`).
- `Papers.arxiv_2609_07949.exists_tenColor_bin_completion_on`: general 10-color bin
  completion for any leaf subset `L ⊆ T.leaves`.
- `Papers.arxiv_2609_07949.lem_bin_completion_a`,
  `Papers.arxiv_2609_07949.lem_bin_completion_b`,
  `Papers.arxiv_2609_07949.lem_bin_completion`: attached-star specialization agreeing with
  `col₀` on `survivingPaths T v w P s t`.
- `Papers.arxiv_2609_07949.exists_tenColor_respectsLeafBins`,
  `Papers.arxiv_2609_07949.exists_tenColor_respectsLeafBins_of_card_internalNodes_le_one`:
  star and single-edge base case obtained with `L = T.leaves`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:ten-colors` (`lem:bin-completion`, lines 287--294; star/single-edge base case, line 303)
and `sec:specialization` (lines 417--424).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph
open scoped Graph

/-! ### 1. Leaf-Subset Local and Crossing Paths -/

section LeafSubsetPaths

variable {V ι : Type*}

/-- Paths in `P` with both endpoints in `L`. -/
def localPathsOn [DecidableEq V] (P : Finset ι) (s t : ι → V) (L : Finset V) : Finset ι :=
  P.filter fun p ↦ s p ∈ L ∧ t p ∈ L

theorem localPathsOn_def [DecidableEq V] (P : Finset ι) (s t : ι → V) (L : Finset V) :
    localPathsOn P s t L = P.filter fun p ↦ s p ∈ L ∧ t p ∈ L := by rfl

@[simp, grind =]
theorem mem_localPathsOn_iff [DecidableEq V] {P : Finset ι} {s t : ι → V} {L : Finset V}
    {p : ι} : p ∈ localPathsOn P s t L ↔ p ∈ P ∧ s p ∈ L ∧ t p ∈ L := by
  rw [localPathsOn_def, Finset.mem_filter]

/-- Paths in `P` with exactly one endpoint in `L`. -/
def crossingPathsOn [DecidableEq V] (P : Finset ι) (s t : ι → V) (L : Finset V) : Finset ι :=
  P.filter fun p ↦ (s p ∈ L ∧ t p ∉ L) ∨ (s p ∉ L ∧ t p ∈ L)

theorem crossingPathsOn_def [DecidableEq V] (P : Finset ι) (s t : ι → V) (L : Finset V) :
    crossingPathsOn P s t L = P.filter fun p ↦ (s p ∈ L ∧ t p ∉ L) ∨ (s p ∉ L ∧ t p ∈ L) := by
  rfl

@[simp, grind =]
theorem mem_crossingPathsOn_iff [DecidableEq V] {P : Finset ι} {s t : ι → V} {L : Finset V}
    {p : ι} :
    p ∈ crossingPathsOn P s t L ↔ p ∈ P ∧ ((s p ∈ L ∧ t p ∉ L) ∨ (s p ∉ L ∧ t p ∈ L)) := by
  rw [crossingPathsOn_def, Finset.mem_filter]

theorem disjoint_localPathsOn_crossingPathsOn [DecidableEq V] (P : Finset ι) (s t : ι → V)
    (L : Finset V) : Disjoint (localPathsOn P s t L) (crossingPathsOn P s t L) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨-, hs, ht⟩ := mem_localPathsOn_iff.mp hp₁
  obtain ⟨-, hcross⟩ := mem_crossingPathsOn_iff.mp hp₂
  rcases hcross with ⟨_, hnt⟩ | ⟨hns, _⟩
  · exact hnt ht
  · exact hns hs

theorem localPathsOn_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (v w : V) (P : Finset ι) (s t : ι → V) :
    localPathsOn P s t (T.starLeaves v w) = localPaths T v w P s t := by
  ext p
  simp

theorem crossingPathsOn_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (v w : V) (P : Finset ι) (s t : ι → V) :
    crossingPathsOn P s t (T.starLeaves v w) = crossingPaths T v w P s t := by
  ext p
  simp

theorem sdiff_localPathsOn_starLeaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] (v w : V) (P : Finset ι) (s t : ι → V) :
    P \ localPathsOn P s t (T.starLeaves v w) = survivingPaths T v w P s t := by
  rw [localPathsOn_starLeaves, ← survivingPaths_eq_sdiff]

theorem localPathsOn_leaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    localPathsOn P s t T.leaves = P := by
  rw [isLeafPathSystem_iff] at hP
  ext p
  simp only [mem_localPathsOn_iff]
  exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, (hP p hp).1, (hP p hp).2.1⟩⟩

theorem crossingPathsOn_leaves {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] {P : Finset ι} {s t : ι → V} (hP : IsLeafPathSystem T P s t) :
    crossingPathsOn P s t T.leaves = ∅ := by
  rw [isLeafPathSystem_iff] at hP
  ext p
  simp only [mem_crossingPathsOn_iff, Finset.notMem_empty, iff_false]
  rintro ⟨hp, ⟨_, hnt⟩ | ⟨hns, _⟩⟩
  · exact hnt (hP p hp).2.1
  · exact hns (hP p hp).1

end LeafSubsetPaths

/-! ### 2. Bin-Completion Multigraph and Line-Graph Degree Bound -/

section BinCompletionMultigraph

variable {V ι κ : Type*}

/-- For a path `p ∈ crossingPathsOn P s t L`, the endpoint of `p` belonging to `L`. -/
def crossingLeafEnd [DecidableEq V] (s t : ι → V) (L : Finset V) (p : ι) : V :=
  if s p ∈ L then s p else t p

theorem crossingLeafEnd_def [DecidableEq V] (s t : ι → V) (L : Finset V) (p : ι) :
    crossingLeafEnd s t L p = if s p ∈ L then s p else t p := by rfl

@[simp, grind =]
theorem crossingLeafEnd_apply [DecidableEq V] (s t : ι → V) (L : Finset V) (p : ι) :
    crossingLeafEnd s t L p = if s p ∈ L then s p else t p := by rfl

private lemma crossingLeafEnd_mem_and_endpoint [DecidableEq V] {P : Finset ι} {s t : ι → V}
    {L : Finset V} {p : ι} (hp : p ∈ crossingPathsOn P s t L) :
    crossingLeafEnd s t L p ∈ L ∧
      (s p = crossingLeafEnd s t L p ∨ t p = crossingLeafEnd s t L p) := by
  obtain ⟨-, ⟨hs, _⟩ | ⟨hns, ht⟩⟩ := mem_crossingPathsOn_iff.mp hp
  · simp [hs]
  · simp [hns, ht]

private lemma crossingLeafEnd_eq_of_mem [DecidableEq V] {P : Finset ι} {s t : ι → V}
    {L : Finset V} {p : ι} (hp : p ∈ crossingPathsOn P s t L) {a : V} (ha : a ∈ L)
    (hend : s p = a ∨ t p = a) : crossingLeafEnd s t L p = a := by
  obtain ⟨-, ⟨hs, hnt⟩ | ⟨hns, ht⟩⟩ := mem_crossingPathsOn_iff.mp hp
  · simp only [crossingLeafEnd_apply, hs, ↓reduceIte]
    exact hend.elim id fun hta ↦ (hnt (hta ▸ ha)).elim
  · simp only [crossingLeafEnd_apply, hns, ↓reduceIte]
    exact hend.elim (fun hsa ↦ (hns (hsa ▸ ha)).elim) id

/-- The bin-completion multigraph on leaf subset `L`: bin vertices `.inl (a, B)` for `a ∈ L` and
`B ∈ (bins a).parts`, crossing-terminal vertices `.inr (crossVertex p)` for
`p ∈ crossingPathsOn P s t L`, and edges `localPathsOn P s t L ∪ crossingPathsOn P s t L`. -/
def binCompletionGraph [DecidableEq V] [DecidableEq ι] (P : Finset ι) (s t : ι → V)
    (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (crossVertex : ι → κ) : Graph ((V × Finset ι) ⊕ κ) ι where
  vertexSet :=
    {x | match x with
      | .inl (a, B) => a ∈ L ∧ B ∈ (bins a).parts
      | .inr k => ∃ p ∈ crossingPathsOn P s t L, crossVertex p = k}
  edgeSet := ((localPathsOn P s t L ∪ crossingPathsOn P s t L : Finset ι) : Set ι)
  IsLink p x y :=
    (p ∈ localPathsOn P s t L ∧
      ((x = .inl (s p, (bins (s p)).part p) ∧ y = .inl (t p, (bins (t p)).part p)) ∨
       (x = .inl (t p, (bins (t p)).part p) ∧ y = .inl (s p, (bins (s p)).part p)))) ∨
    (p ∈ crossingPathsOn P s t L ∧
      ((x = .inl (crossingLeafEnd s t L p, (bins (crossingLeafEnd s t L p)).part p) ∧
          y = .inr (crossVertex p)) ∨
       (x = .inr (crossVertex p) ∧
          y = .inl (crossingLeafEnd s t L p, (bins (crossingLeafEnd s t L p)).part p))))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨hloc, hxy | hxy⟩ | ⟨hcross, hxy | hxy⟩
    · exact Or.inl ⟨hloc, Or.inr hxy.symm⟩
    · exact Or.inl ⟨hloc, Or.inl hxy.symm⟩
    · exact Or.inr ⟨hcross, Or.inr hxy.symm⟩
    · exact Or.inr ⟨hcross, Or.inl hxy.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink p x y v w h1 h2 := by
    rcases h1 with ⟨hloc1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hcross1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases h2 with ⟨hloc2, ⟨hv, hw⟩ | ⟨hv, hw⟩⟩ | ⟨hcross2, ⟨hv, hw⟩ | ⟨hv, hw⟩⟩
    all_goals
      try exact absurd hcross2 (Finset.disjoint_left.mp
        (disjoint_localPathsOn_crossingPathsOn P s t L) hloc1)
    all_goals
      try exact absurd hcross1 (Finset.disjoint_left.mp
        (disjoint_localPathsOn_crossingPathsOn P s t L) hloc2)
    all_goals first | exact Or.inl hv.symm | exact Or.inr hw.symm
  edge_mem_iff_exists_isLink p := by
    simp only [Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro (hloc | hcross)
      · exact ⟨_, _, Or.inl ⟨hloc, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨_, _, Or.inr ⟨hcross, Or.inl ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨_, _, ⟨hloc, _⟩ | ⟨hcross, _⟩⟩
      · exact Or.inl hloc
      · exact Or.inr hcross
  left_mem_of_isLink p x y h := by
    rcases h with ⟨hloc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hcross, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · obtain ⟨hpP, hs, -⟩ := mem_localPathsOn_iff.mp hloc
      exact ⟨hs, (bins (s p)).part_mem.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inl rfl⟩)⟩
    · obtain ⟨hpP, -, ht⟩ := mem_localPathsOn_iff.mp hloc
      exact ⟨ht, (bins (t p)).part_mem.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inr rfl⟩)⟩
    · obtain ⟨hpP, -⟩ := mem_crossingPathsOn_iff.mp hcross
      obtain ⟨haL, hend⟩ := crossingLeafEnd_mem_and_endpoint hcross
      exact ⟨haL, (bins _).part_mem.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, hend⟩)⟩
    · exact ⟨p, hcross, rfl⟩

/-- Case (a) bin-completion multigraph: each crossing path receives its own separate new leaf
`.inr p`. -/
def binCompletionGraphSeparate [DecidableEq V] [DecidableEq ι] (P : Finset ι) (s t : ι → V)
    (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    Graph ((V × Finset ι) ⊕ ι) ι :=
  binCompletionGraph P s t L bins id

theorem binCompletionGraphSeparate_def [DecidableEq V] [DecidableEq ι] (P : Finset ι)
    (s t : ι → V) (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    binCompletionGraphSeparate P s t L bins = binCompletionGraph P s t L bins id := by rfl

/-- Case (b) bin-completion multigraph: all crossing paths share one common vertex `.inr ()`. -/
def binCompletionGraphCommon [DecidableEq V] [DecidableEq ι] (P : Finset ι) (s t : ι → V)
    (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    Graph ((V × Finset ι) ⊕ Unit) ι :=
  binCompletionGraph P s t L bins fun _ ↦ ()

theorem binCompletionGraphCommon_def [DecidableEq V] [DecidableEq ι] (P : Finset ι)
    (s t : ι → V) (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) :
    binCompletionGraphCommon P s t L bins = binCompletionGraph P s t L bins fun _ ↦ () := by rfl

@[simp, grind =]
theorem mem_vertexSet_binCompletionGraph_inl_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {a : V} {B : Finset ι} :
    Sum.inl (a, B) ∈ V(binCompletionGraph P s t L bins crossVertex) ↔
      a ∈ L ∧ B ∈ (bins a).parts := by rfl

@[simp, grind =]
theorem mem_vertexSet_binCompletionGraph_inr_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {k : κ} :
    Sum.inr k ∈ V(binCompletionGraph P s t L bins crossVertex) ↔
      ∃ p ∈ crossingPathsOn P s t L, crossVertex p = k := by rfl

@[simp, grind =]
theorem mem_edgeSet_binCompletionGraph_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {p : ι} :
    p ∈ E(binCompletionGraph P s t L bins crossVertex) ↔
      p ∈ localPathsOn P s t L ∨ p ∈ crossingPathsOn P s t L := by
  change p ∈ ((localPathsOn P s t L ∪ crossingPathsOn P s t L : Finset ι) : Set ι) ↔ _
  simp

theorem binCompletionGraph_isLink_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {p : ι} {x y : (V × Finset ι) ⊕ κ} :
    (binCompletionGraph P s t L bins crossVertex).IsLink p x y ↔
      (p ∈ localPathsOn P s t L ∧
        ((x = .inl (s p, (bins (s p)).part p) ∧ y = .inl (t p, (bins (t p)).part p)) ∨
         (x = .inl (t p, (bins (t p)).part p) ∧ y = .inl (s p, (bins (s p)).part p)))) ∨
      (p ∈ crossingPathsOn P s t L ∧
        ((x = .inl (crossingLeafEnd s t L p, (bins (crossingLeafEnd s t L p)).part p) ∧
            y = .inr (crossVertex p)) ∨
         (x = .inr (crossVertex p) ∧
            y = .inl (crossingLeafEnd s t L p, (bins (crossingLeafEnd s t L p)).part p)))) := by
  rfl

theorem binCompletionGraph_inc_inl_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {p : ι} {a : V} {B : Finset ι} (ha : a ∈ L)
    (hB : B ∈ (bins a).parts) :
    (binCompletionGraph P s t L bins crossVertex).Inc p (.inl (a, B)) ↔ p ∈ B := by
  constructor
  · rintro ⟨y, hy⟩
    rw [binCompletionGraph_isLink_iff] at hy
    rcases hy with ⟨hloc, ⟨hx, _⟩ | ⟨hx, _⟩⟩ | ⟨hcross, ⟨hx, _⟩ | ⟨hx, _⟩⟩
    · obtain ⟨hpP, -⟩ := mem_localPathsOn_iff.mp hloc
      cases hx
      exact (bins (s p)).mem_part_self.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inl rfl⟩)
    · obtain ⟨hpP, -⟩ := mem_localPathsOn_iff.mp hloc
      cases hx
      exact (bins (t p)).mem_part_self.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, Or.inr rfl⟩)
    · obtain ⟨hpP, -⟩ := mem_crossingPathsOn_iff.mp hcross
      obtain ⟨-, hend⟩ := crossingLeafEnd_mem_and_endpoint hcross
      cases hx
      exact (bins _).mem_part_self.mpr (mem_pathsEndingAt_iff.mpr ⟨hpP, hend⟩)
    · cases hx
  · intro hpB
    obtain ⟨hpP, hend⟩ := mem_pathsEndingAt_iff.mp ((bins a).subset hB hpB)
    have hpart : (bins a).part p = B := (bins a).part_eq_of_mem hB hpB
    by_cases hboth : s p ∈ L ∧ t p ∈ L
    · have hloc : p ∈ localPathsOn P s t L := mem_localPathsOn_iff.mpr ⟨hpP, hboth⟩
      rcases hend with rfl | rfl
      · refine ⟨_, (binCompletionGraph_isLink_iff).mpr (Or.inl ⟨hloc, Or.inl ⟨?_, rfl⟩⟩)⟩
        rw [hpart]
      · refine ⟨_, (binCompletionGraph_isLink_iff).mpr (Or.inl ⟨hloc, Or.inr ⟨?_, rfl⟩⟩)⟩
        rw [hpart]
    · have hcross : p ∈ crossingPathsOn P s t L := by
        refine mem_crossingPathsOn_iff.mpr ⟨hpP, ?_⟩
        rcases hend with rfl | rfl
        · exact Or.inl ⟨ha, fun ht ↦ hboth ⟨ha, ht⟩⟩
        · exact Or.inr ⟨fun hs ↦ hboth ⟨hs, ha⟩, ha⟩
      have hce : crossingLeafEnd s t L p = a := crossingLeafEnd_eq_of_mem hcross ha hend
      refine ⟨_, (binCompletionGraph_isLink_iff).mpr (Or.inr ⟨hcross, Or.inl ⟨?_, rfl⟩⟩)⟩
      rw [hce, hpart]

theorem binCompletionGraph_incidenceSet_inl [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {a : V} {B : Finset ι} (ha : a ∈ L) (hB : B ∈ (bins a).parts) :
    (binCompletionGraph P s t L bins crossVertex).incidenceSet (.inl (a, B)) = (B : Set ι) := by
  ext p
  rw [Graph.mem_incidenceSet, Finset.mem_coe]
  exact binCompletionGraph_inc_inl_iff ha hB

theorem binCompletionGraph_inc_inr_iff [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} {p : ι} {k : κ} :
    (binCompletionGraph P s t L bins crossVertex).Inc p (.inr k) ↔
      p ∈ crossingPathsOn P s t L ∧ crossVertex p = k := by
  constructor
  · rintro ⟨y, hy⟩
    rw [binCompletionGraph_isLink_iff] at hy
    rcases hy with ⟨_, ⟨hx, _⟩ | ⟨hx, _⟩⟩ | ⟨hcross, ⟨hx, _⟩ | ⟨hx, _⟩⟩
    · cases hx
    · cases hx
    · cases hx
    · exact ⟨hcross, (Sum.inr.inj hx).symm⟩
  · rintro ⟨hcross, rfl⟩
    exact ⟨_, (binCompletionGraph_isLink_iff).mpr (Or.inr ⟨hcross, Or.inr ⟨rfl, rfl⟩⟩)⟩

theorem binCompletionGraph_incidenceSet_inr [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {crossVertex : ι → κ} (k : κ) :
    (binCompletionGraph P s t L bins crossVertex).incidenceSet (.inr k) =
      {p : ι | p ∈ crossingPathsOn P s t L ∧ crossVertex p = k} := by
  ext p
  simp only [Graph.mem_incidenceSet, binCompletionGraph_inc_inr_iff, Set.mem_ofPred_eq]

theorem loopless_binCompletionGraph {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) (L : Finset V)
    (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)) (crossVertex : ι → κ) :
    (binCompletionGraph P s t L bins crossVertex).Loopless := by
  rw [isLeafPathSystem_iff] at hP
  refine ⟨fun p x hloop ↦ ?_⟩
  rw [← Graph.isLink_self_iff, binCompletionGraph_isLink_iff] at hloop
  rcases hloop with ⟨hloc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have heq := h1.symm.trans h2
    have hst : s p = t p := congrArg Prod.fst (Sum.inl.inj heq)
    exact (hP p (mem_localPathsOn_iff.mp hloc).1).2.2 hst
  · have heq := h2.symm.trans h1
    have hst : s p = t p := congrArg Prod.fst (Sum.inl.inj heq)
    exact (hP p (mem_localPathsOn_iff.mp hloc).1).2.2 hst
  · exact Sum.inl_ne_inr (h1.symm.trans h2)
  · exact Sum.inl_ne_inr (h2.symm.trans h1)

theorem finite_edgeSet_binCompletionGraph [DecidableEq V] [DecidableEq ι] (P : Finset ι)
    (s t : ι → V) (L : Finset V) (bins : ∀ a : V, Finpartition (pathsEndingAt P s t a))
    (crossVertex : ι → κ) :
    Finite E(binCompletionGraph P s t L bins crossVertex) :=
  Set.Finite.to_subtype (Finset.finite_toSet (localPathsOn P s t L ∪ crossingPathsOn P s t L))

theorem binCompletionGraph_incidenceCount_le [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6) (crossVertex : ι → κ)
    (hcross : ∀ k : κ, {p : ι | p ∈ crossingPathsOn P s t L ∧ crossVertex p = k}.ncard ≤ 6)
    {x : (V × Finset ι) ⊕ κ} (hx : x ∈ V(binCompletionGraph P s t L bins crossVertex)) :
    (binCompletionGraph P s t L bins crossVertex).incidenceCount x ≤ 6 := by
  rw [Graph.incidenceCount_def]
  rcases x with ⟨a, B⟩ | k
  · obtain ⟨ha, hB⟩ := (mem_vertexSet_binCompletionGraph_inl_iff).mp hx
    rw [binCompletionGraph_incidenceSet_inl ha hB, Set.ncard_coe_finset]
    exact hbins_six a ha B hB
  · rw [binCompletionGraph_incidenceSet_inr k]
    exact hcross k

/-- In both cases (a) and (b), the bin-completion multigraph has maximum vertex incidence count at
most `6`, so every vertex of its line graph has degree at most `2 * 6 - 2 = 10`. -/
theorem binCompletionGraph_lineGraph_degree_le_ten {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {L : Finset V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6) (crossVertex : ι → κ)
    (hcross : ∀ k : κ, {p : ι | p ∈ crossingPathsOn P s t L ∧ crossVertex p = k}.ncard ≤ 6)
    [Fintype E(binCompletionGraph P s t L bins crossVertex)]
    [DecidableRel (binCompletionGraph P s t L bins crossVertex).lineGraph.Adj]
    (e : E(binCompletionGraph P s t L bins crossVertex)) :
    (binCompletionGraph P s t L bins crossVertex).lineGraph.degree e ≤ 10 := by
  have _ : (binCompletionGraph P s t L bins crossVertex).Loopless :=
    loopless_binCompletionGraph hP L bins crossVertex
  exact (Graph.degree_lineGraph_le_two_mul_sub_two _ (Δ := 6)
    (fun _ hx ↦ binCompletionGraph_incidenceCount_le hbins_six crossVertex hcross hx) e)

theorem binCompletionGraphSeparate_lineGraph_degree_le_ten {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {L : Finset V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6)
    [Fintype E(binCompletionGraphSeparate P s t L bins)]
    [DecidableRel (binCompletionGraphSeparate P s t L bins).lineGraph.Adj]
    (e : E(binCompletionGraphSeparate P s t L bins)) :
    (binCompletionGraphSeparate P s t L bins).lineGraph.degree e ≤ 10 := by
  have hloop : (binCompletionGraphSeparate P s t L bins).Loopless := by
    rw [binCompletionGraphSeparate_def]
    exact loopless_binCompletionGraph hP L bins id
  have hdeg : ∀ x ∈ V(binCompletionGraphSeparate P s t L bins),
      (binCompletionGraphSeparate P s t L bins).incidenceCount x ≤ 6 := by
    rw [binCompletionGraphSeparate_def]
    refine fun _ hx ↦ binCompletionGraph_incidenceCount_le hbins_six id (fun k ↦ ?_) hx
    exact (Set.ncard_le_ncard
      (show {p : ι | p ∈ crossingPathsOn P s t L ∧ id p = k} ⊆ {k} from fun _ hp ↦ hp.2)
      (Set.finite_singleton k)).trans (by simp)
  exact Graph.degree_lineGraph_le_two_mul_sub_two _ (Δ := 6) hdeg e

theorem binCompletionGraphCommon_lineGraph_degree_le_ten {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {L : Finset V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6)
    (hsix : (crossingPathsOn P s t L).card ≤ 6)
    [Fintype E(binCompletionGraphCommon P s t L bins)]
    [DecidableRel (binCompletionGraphCommon P s t L bins).lineGraph.Adj]
    (e : E(binCompletionGraphCommon P s t L bins)) :
    (binCompletionGraphCommon P s t L bins).lineGraph.degree e ≤ 10 := by
  have hloop : (binCompletionGraphCommon P s t L bins).Loopless := by
    rw [binCompletionGraphCommon_def]
    exact loopless_binCompletionGraph hP L bins fun _ ↦ ()
  have hdeg : ∀ x ∈ V(binCompletionGraphCommon P s t L bins),
      (binCompletionGraphCommon P s t L bins).incidenceCount x ≤ 6 := by
    rw [binCompletionGraphCommon_def]
    refine fun _ hx ↦
      binCompletionGraph_incidenceCount_le hbins_six (fun _ ↦ ()) (fun _ ↦ ?_) hx
    have hsub : {p : ι | p ∈ crossingPathsOn P s t L ∧ () = ()} ⊆
        (crossingPathsOn P s t L : Set ι) := fun _ hp ↦ hp.1
    exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (by simpa using hsix)
  exact Graph.degree_lineGraph_le_two_mul_sub_two _ (Δ := 6) hdeg e

end BinCompletionMultigraph

/-! ### 3. General Leaf-Subset 10-Color Bin Completion -/

section GeneralCompletion

variable {V ι : Type*}

private theorem coloring_from_binCompletionGraph [DecidableEq V] [DecidableEq ι] {P : Finset ι}
    {s t : ι → V} {L : Finset V} {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    {κ : Type*} {crossVertex : ι → κ} {G : Graph ((V × Finset ι) ⊕ κ) ι}
    (hG : G = binCompletionGraph P s t L bins crossVertex) (c : G.EdgeColoring (Fin 10))
    (col₀ : ι → Fin 10)
    (hc_cross : ∀ p ∈ crossingPathsOn P s t L, ∀ hp : p ∈ E(G), c ⟨p, hp⟩ = col₀ p) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ P \ localPathsOn P s t L, col p = col₀ p) ∧
      ∀ a ∈ L, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  subst hG
  let G := binCompletionGraph P s t L bins crossVertex
  let col : ι → Fin 10 := fun p ↦
    if hp : p ∈ localPathsOn P s t L then
      c ⟨p, (mem_edgeSet_binCompletionGraph_iff).mpr (Or.inl hp)⟩
    else col₀ p
  refine ⟨col, fun p hp ↦ dite_eq_right_iff.mpr fun h ↦ ((Finset.mem_sdiff.mp hp).2 h).elim,
    fun a ha B hB ↦ ?_⟩
  have hcol_eq : ∀ p ∈ B, ∃ hp : p ∈ E(G), col p = c ⟨p, hp⟩ := fun p hpB ↦ by
    by_cases hloc : p ∈ localPathsOn P s t L
    · refine ⟨(mem_edgeSet_binCompletionGraph_iff).mpr (Or.inl hloc), ?_⟩
      simp only [col, hloc, ↓reduceDIte]
    · have hp_inc : p ∈ G.incidenceSet (.inl (a, B)) :=
        (binCompletionGraph_incidenceSet_inl ha hB).symm ▸ Finset.mem_coe.mpr hpB
      have hpE : p ∈ E(G) := G.incidenceSet_subset_edgeSet _ hp_inc
      rcases (mem_edgeSet_binCompletionGraph_iff).mp hpE with hloc' | hcross
      · exact (hloc hloc').elim
      · exact ⟨hpE, (dite_eq_right_iff.mpr fun h ↦ (hloc h).elim).trans
          (hc_cross p hcross hpE).symm⟩
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hp₁E, hc₁⟩ := hcol_eq p₁ hp₁
  obtain ⟨hp₂E, hc₂⟩ := hcol_eq p₂ hp₂
  have h1 : (⟨p₁, hp₁E⟩ : E(G)) ∈ Subtype.val ⁻¹' G.incidenceSet (.inl (a, B)) := by
    change p₁ ∈ G.incidenceSet (.inl (a, B))
    rw [binCompletionGraph_incidenceSet_inl ha hB]
    exact hp₁
  have h2 : (⟨p₂, hp₂E⟩ : E(G)) ∈ Subtype.val ⁻¹' G.incidenceSet (.inl (a, B)) := by
    change p₂ ∈ G.incidenceSet (.inl (a, B))
    rw [binCompletionGraph_incidenceSet_inl ha hB]
    exact hp₂
  exact congrArg Subtype.val
    (c.injOn_incidenceSet (.inl (a, B)) h1 h2 (hc₁.symm.trans (heq.trans hc₂)))

private theorem exists_tenColor_bin_completion_caseA {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {L : Finset V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hcol₀ : ∀ a ∈ L, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ crossingPathsOn P s t L : Finset ι) : Set ι))
    (hfour : ∀ a ∈ L, ∀ B ∈ (bins a).parts, (B ∩ crossingPathsOn P s t L).card ≤ 4) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ P \ localPathsOn P s t L, col p = col₀ p) ∧
      ∀ a ∈ L, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  classical
  let G := binCompletionGraph P s t L bins id
  have _ : G.Loopless := loopless_binCompletionGraph hP L bins id
  have _ : Finite E(G) := finite_edgeSet_binCompletionGraph P s t L bins id
  have hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ 6 := fun x hx ↦
    binCompletionGraph_incidenceCount_le hbins_six id (fun k ↦
      (Set.ncard_le_ncard
        (show {p : ι | p ∈ crossingPathsOn P s t L ∧ id p = k} ⊆ {k} from fun _ hp ↦ hp.2)
        (Set.finite_singleton k)).trans (by simp)) hx
  have hpre : G.IsProperPrecoloring (crossingPathsOn P s t L : Set ι) col₀ := by
    rw [Graph.isProperPrecoloring_iff]
    refine ⟨fun p hp ↦ (mem_edgeSet_binCompletionGraph_iff).mpr (Or.inr hp), ?_⟩
    intro e₁ e₂ x he₁ he₂ hne hinc₁ hinc₂
    rcases x with ⟨a, B⟩ | q
    · have hmem := Graph.Inc.vertex_mem hinc₁
      obtain ⟨ha, hB⟩ := (mem_vertexSet_binCompletionGraph_inl_iff).mp hmem
      have h1 : e₁ ∈ (B ∩ crossingPathsOn P s t L : Finset ι) := Finset.mem_inter.mpr
        ⟨(binCompletionGraph_inc_inl_iff ha hB).mp hinc₁, he₁⟩
      have h2 : e₂ ∈ (B ∩ crossingPathsOn P s t L : Finset ι) := Finset.mem_inter.mpr
        ⟨(binCompletionGraph_inc_inl_iff ha hB).mp hinc₂, he₂⟩
      exact fun heq ↦ hne (hcol₀ a ha B hB h1 h2 heq)
    · have h1 := (binCompletionGraph_inc_inr_iff.mp hinc₁).2
      have h2 := (binCompletionGraph_inc_inr_iff.mp hinc₂).2
      exact (hne (h1.trans h2.symm)).elim
  have hpre_deg : ∀ x ∈ V(G),
      (G.incidenceSet x ∩ (crossingPathsOn P s t L : Set ι)).ncard ≤ 6 - 2 := by
    intro x hx
    rcases x with ⟨a, B⟩ | q
    · obtain ⟨ha, hB⟩ := (mem_vertexSet_binCompletionGraph_inl_iff).mp hx
      have hinter : G.incidenceSet (.inl (a, B)) ∩ (crossingPathsOn P s t L : Set ι) =
          ((B ∩ crossingPathsOn P s t L : Finset ι) : Set ι) := by
        rw [binCompletionGraph_incidenceSet_inl ha hB, ← Finset.coe_inter]
      rw [hinter, Set.ncard_coe_finset]
      exact hfour a ha B hB
    · have hsub : G.incidenceSet (.inr q) ∩ (crossingPathsOn P s t L : Set ι) ⊆ {q} := by
        rintro p ⟨hp, -⟩
        exact (binCompletionGraph_inc_inr_iff.mp hp).2
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton q)).trans (by simp)
  obtain ⟨c, hext⟩ := G.exists_edgeColoring_extending_of_precolorDegree_le (Δ := 6) (by decide)
    hdeg hpre hpre_deg (by simp)
  exact coloring_from_binCompletionGraph rfl c col₀
    fun p hp hpE ↦ (Graph.extendsPrecoloring_iff.mp hext) ⟨p, hpE⟩ hp

private theorem exists_tenColor_bin_completion_caseB {T : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {L : Finset V}
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hsix : (crossingPathsOn P s t L).card ≤ 6)
    (hinj_cross : Set.InjOn col₀ (crossingPathsOn P s t L : Set ι)) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ P \ localPathsOn P s t L, col p = col₀ p) ∧
      ∀ a ∈ L, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  classical
  let G := binCompletionGraph P s t L bins fun _ ↦ ()
  have _ : G.Loopless := loopless_binCompletionGraph hP L bins fun _ ↦ ()
  have _ : Finite E(G) := finite_edgeSet_binCompletionGraph P s t L bins fun _ ↦ ()
  have hdeg : ∀ x ∈ V(G), G.incidenceCount x ≤ 6 := fun x hx ↦
    binCompletionGraph_incidenceCount_le hbins_six (fun _ ↦ ()) (fun _ ↦ by
      have hsub : {p : ι | p ∈ crossingPathsOn P s t L ∧ () = ()} ⊆
          (crossingPathsOn P s t L : Set ι) := fun _ hp ↦ hp.1
      exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (by simpa using hsix)) hx
  have hinj_inr : Set.InjOn col₀ (G.incidenceSet (.inr ())) := by
    have hset : G.incidenceSet (.inr ()) = (crossingPathsOn P s t L : Set ι) := by
      rw [show G.incidenceSet (.inr ()) = {p : ι | p ∈ crossingPathsOn P s t L ∧ () = ()} from
        binCompletionGraph_incidenceSet_inr ()]
      ext p
      simp only [Set.mem_ofPred_eq, and_true, Finset.mem_coe]
    rw [hset]
    exact hinj_cross
  obtain ⟨c, hmatch⟩ := G.exists_edgeColoring_matching_at_vertex (Δ := 6) (by decide) hdeg
    (by simp) (.inr ()) hinj_inr
  exact coloring_from_binCompletionGraph rfl c col₀
    fun p hp hpE ↦ hmatch ⟨p, hpE⟩ (binCompletionGraph_inc_inr_iff.mpr ⟨hp, rfl⟩)

/-- **General 10-color bin completion** on any leaf subset `L ⊆ T.leaves`: given `col₀`
already coloring the crossing paths `crossingPathsOn P s t L` injectively within each bin at
`L`, if either (a) every bin at `L` has at most `4` crossing paths or (b) there are at most `6`
crossing paths altogether with pairwise distinct `col₀`-colors, then `col₀` can be modified on
`localPathsOn P s t L` (preserving all paths outside `localPathsOn P s t L`) so that every bin
at `L` receives pairwise distinct colors. -/
theorem exists_tenColor_bin_completion_on {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) (L : Finset V) (hL : ∀ x ∈ L, x ∈ T.leaves)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hcol₀ : ∀ a ∈ L, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ crossingPathsOn P s t L : Finset ι) : Set ι))
    (hcase :
      (∀ a ∈ L, ∀ B ∈ (bins a).parts, (B ∩ crossingPathsOn P s t L).card ≤ 4) ∨
      ((crossingPathsOn P s t L).card ≤ 6 ∧
        Set.InjOn col₀ (crossingPathsOn P s t L : Set ι))) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ P \ localPathsOn P s t L, col p = col₀ p) ∧
      ∀ a ∈ L, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  have hbins_L : ∀ a ∈ L, ∀ B ∈ (bins a).parts, B.card ≤ 6 :=
    fun a ha ↦ hbins_six a (hL a ha)
  rcases hcase with hfour | ⟨hsix, hinj_cross⟩
  · exact exists_tenColor_bin_completion_caseA hP hbins_L col₀ hcol₀ hfour
  · exact exists_tenColor_bin_completion_caseB hP hbins_L col₀ hsix hinj_cross

end GeneralCompletion

/-! ### 4. Attached-Star Specialization and Base Case -/

section AttachedStarSpecialization

variable {V ι : Type*}

/-- Case (a) of the bin-completion lemma on an attached star `(v, w)`: if every bin at
`T.starLeaves v w` has size at most `6` and contains at most `4` crossing paths (which are
pairwise distinct under `col₀`), then there exists `col : ι → Fin 10` agreeing with `col₀` on
`survivingPaths T v w P s t` and injective on every bin at `T.starLeaves v w`. -/
theorem lem_bin_completion_a {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hcol₀ : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ crossingPaths T v w P s t : Finset ι) : Set ι))
    (hfour : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
      (B ∩ crossingPaths T v w P s t).card ≤ 4) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ survivingPaths T v w P s t, col p = col₀ p) ∧
      ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  have hcol₀' : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ crossingPathsOn P s t (T.starLeaves v w) : Finset ι) : Set ι) := by
    simpa only [crossingPathsOn_starLeaves] using hcol₀
  have hfour' : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
      (B ∩ crossingPathsOn P s t (T.starLeaves v w)).card ≤ 4 := by
    simpa only [crossingPathsOn_starLeaves] using hfour
  obtain ⟨col, hagree, hinj⟩ :=
    exists_tenColor_bin_completion_caseA hP hbins_six col₀ hcol₀' hfour'
  rw [sdiff_localPathsOn_starLeaves] at hagree
  exact ⟨col, hagree, hinj⟩

/-- Case (b) of the bin-completion lemma on an attached star `(v, w)`: if every bin at
`T.starLeaves v w` has size at most `6`, there are at most `6` crossing paths altogether, and
`col₀` assigns pairwise distinct colors to all crossing paths, then there exists
`col : ι → Fin 10` agreeing with `col₀` on `survivingPaths T v w P s t` and injective on every
bin at `T.starLeaves v w`. -/
theorem lem_bin_completion_b {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hsix : (crossingPaths T v w P s t).card ≤ 6)
    (hinj_cross : Set.InjOn col₀ (crossingPaths T v w P s t : Set ι)) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ survivingPaths T v w P s t, col p = col₀ p) ∧
      ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  have hsix' : (crossingPathsOn P s t (T.starLeaves v w)).card ≤ 6 := by
    simpa only [crossingPathsOn_starLeaves] using hsix
  have hinj' : Set.InjOn col₀ (crossingPathsOn P s t (T.starLeaves v w) : Set ι) := by
    simpa only [crossingPathsOn_starLeaves] using hinj_cross
  obtain ⟨col, hagree, hinj⟩ :=
    exists_tenColor_bin_completion_caseB hP hbins_six col₀ hsix' hinj'
  rw [sdiff_localPathsOn_starLeaves] at hagree
  exact ⟨col, hagree, hinj⟩

/-- Combined bin-completion lemma (`lem:bin-completion`) on an attached star `(v, w)`: under
either (a) at most `4` crossing paths per bin or (b) at most `6` crossing paths altogether with
pairwise distinct `col₀`-colors, `col₀` can be completed on local paths so that all bins at
`T.starLeaves v w` receive pairwise distinct colors and all surviving paths keep their
`col₀`-colors. -/
theorem lem_bin_completion {T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    {v w : V} {P : Finset ι} [DecidableEq ι] {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, B.card ≤ 6) (col₀ : ι → Fin 10)
    (hcol₀ : ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts,
      Set.InjOn col₀ ((B ∩ crossingPaths T v w P s t : Finset ι) : Set ι))
    (hcase :
      (∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, (B ∩ crossingPaths T v w P s t).card ≤ 4) ∨
      ((crossingPaths T v w P s t).card ≤ 6 ∧
        Set.InjOn col₀ (crossingPaths T v w P s t : Set ι))) :
    ∃ col : ι → Fin 10,
      (∀ p ∈ survivingPaths T v w P s t, col p = col₀ p) ∧
      ∀ a ∈ T.starLeaves v w, ∀ B ∈ (bins a).parts, Set.InjOn col (B : Set ι) := by
  rcases hcase with hfour | ⟨hsix, hinj_cross⟩
  · exact lem_bin_completion_a hP hbins_six col₀ hcol₀ hfour
  · exact lem_bin_completion_b hP hbins_six col₀ hsix hinj_cross

/-- Unconditional 10-color leaf-bin completion on `L = T.leaves` (where `crossingPathsOn = ∅` so
condition (b) holds vacuously). -/
theorem exists_tenColor_respectsLeafBins {T : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] [DecidableEq ι] {P : Finset ι} {s t : ι → V}
    (hP : IsLeafPathSystem T P s t) {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6) :
    ∃ col : ι → Fin 10, RespectsLeafBins T bins col := by
  have hcross_empty : crossingPathsOn P s t T.leaves = ∅ := crossingPathsOn_leaves hP
  obtain ⟨col, -, hinj⟩ := exists_tenColor_bin_completion_on hP T.leaves (fun _ h ↦ h) hbins_six
    (fun _ ↦ 0) (fun _ _ _ _ ↦ by simp [hcross_empty])
    (Or.inr ⟨by simp [hcross_empty], by simp [hcross_empty]⟩)
  exact ⟨col, respectsLeafBins_iff.mpr hinj⟩

/-- Star and single-edge base case (`T.internalNodes.card ≤ 1`): applying
`exists_tenColor_bin_completion_on` with `L = T.leaves` gives a `10`-coloring satisfying both
`RespectsLeafBins T bins col` and `IsValidPathColoring T hT u P s t col`. -/
theorem exists_tenColor_respectsLeafBins_of_card_internalNodes_le_one {T : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel T.Adj] (hT : T.IsTree)
    (hint : T.internalNodes.card ≤ 1) {u : Sym2 V → ℕ} {P : Finset ι} [DecidableEq ι]
    {s t : ι → V} (hP : IsLeafPathSystem T P s t)
    {bins : ∀ a : V, Finpartition (pathsEndingAt P s t a)}
    (hbins_six : ∀ a ∈ T.leaves, ∀ B ∈ (bins a).parts, B.card ≤ 6)
    (hbins_cap : ∀ a ∈ T.leaves, ∀ v : V, T.Adj a v → (bins a).parts.card ≤ u s(a, v)) :
    ∃ col : ι → Fin 10,
      RespectsLeafBins T bins col ∧ IsValidPathColoring T hT u P s t col := by
  obtain ⟨col, hresp⟩ := exists_tenColor_respectsLeafBins hP hbins_six
  exact ⟨col, hresp,
    isValidPathColoring_of_card_internalNodes_le_one hT hint hP hbins_cap hresp⟩

end AttachedStarSpecialization

end Papers.arxiv_2609_07949
