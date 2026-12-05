module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Heng, Yi Sun, Jianhua Guo, "An
   efficient recursive decomposition algorithm for undirected graphs", arXiv:2602.19189 (v1),
   https://arxiv.org/abs/2602.19189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19189.ExampleFig1

import Mathlib.Tactic.FinCases

/-!
# Worked Example: Eight-Vertex RDA Components, Separators, and Atoms (Example 3.5 & Corollary 3.6)

This module completes the formalization of the eight-vertex worked decomposition example from
Section 3 of Pei Heng, Yi Sun, and Jianhua Guo, *An efficient recursive
decomposition algorithm for undirected graphs* (`arXiv:2602.19189v1`):

- Single-component verification for each complement `V_i \ H_i` in Iterations 1–4
  (`isConnectedComponentOf_fig1_iter1_compl` .. `isConnectedComponentOf_fig1_iter4_compl`,
  line 541).
- Clique minimal separator verification for the four boundary sets `{5}`, `{4, 5}`, `{2, 5}`,
  and `{1}` (Corollary 3.6).
- Individual atom proofs for all five output sets `fig1Atom1 = {5, 6}`, `fig1Atom2 = {4, 5, 7}`,
  `fig1Atom3 = {2, 3, 4, 5}`, `fig1Atom4 = {1, 2, 5}`, and `fig1Atom5 = {0, 1}`.
- End-to-end evaluation of `rdaTraceAux`, `rdaAtoms`, and `prdaAtoms`, together with the
  exhaustive atom classification `isAtom_fig1Graph_iff`.

## Main declarations

- `Papers.arxiv_2602_19189.isConnectedComponentOf_fig1_iter1_compl` ..
  `Papers.arxiv_2602_19189.isConnectedComponentOf_fig1_iter4_compl`
- `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig1_r`,
  `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig1_br`,
  `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig1_lr`,
  `Papers.arxiv_2602_19189.isCliqueMinimalSeparator_fig1_t`
- `Papers.arxiv_2602_19189.isAtom_fig1Atom1` .. `Papers.arxiv_2602_19189.isAtom_fig1Atom5`
- `Papers.arxiv_2602_19189.fig1_rdaTraceAux`, `Papers.arxiv_2602_19189.fig1_rdaAtoms`,
  `Papers.arxiv_2602_19189.fig1_prdaAtoms`, `Papers.arxiv_2602_19189.isAtom_fig1Graph_iff`

## Source correspondence

- `main.tex`, Section 3 (lines 485–496, 541):
  Example 3.5, Corollary 3.6, and the single-component
  remark on line 541.
-/

public section

namespace Papers.arxiv_2602_19189

open SimpleGraph

section EightVertexExampleAtoms

private lemma isClique_fig1Atom1 : fig1Graph.IsClique fig1Atom1 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom1_def]; fin_cases u <;> fin_cases v <;> decide

private lemma isClique_fig1Atom2 : fig1Graph.IsClique fig1Atom2 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom2_def]; fin_cases u <;> fin_cases v <;> decide

private lemma isClique_fig1Atom4 : fig1Graph.IsClique fig1Atom4 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom4_def]; fin_cases u <;> fin_cases v <;> decide

private lemma isClique_fig1Atom5 : fig1Graph.IsClique fig1Atom5 := by
  intro u hu v hv; revert hu hv; simp only [fig1Atom5_def]; fin_cases u <;> fin_cases v <;> decide

private lemma connected_induce_fig1_iter1_compl :
    (fig1Graph.induce (fig1Verts1 \ fig1Atom1)).Connected := by
  have hEq : fig1Verts1 \ fig1Atom1 = ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := by
    ext w; simp only [Set.mem_sdiff, fig1Verts1_def, fig1Atom1_def]; fin_cases w <;> decide
  rw [hEq, connected_iff]
  let c0 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨0, by simp⟩
  let c1 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨1, by simp⟩
  let c2 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨2, by simp⟩
  let c3 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨3, by simp⟩
  let c4 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨4, by simp⟩
  let c7 : ({0, 1, 2, 3, 4, 7} : Set (Fin 8)) := ⟨7, by simp⟩
  have h10 : (fig1Graph.induce {0, 1, 2, 3, 4, 7}).Reachable c2 c0 :=
    (Adj.reachable (v := c1) (by decide)).trans (Adj.reachable (by decide))
  have h14 : (fig1Graph.induce {0, 1, 2, 3, 4, 7}).Reachable c2 c4 :=
    (Adj.reachable (v := c3) (by decide)).trans (Adj.reachable (by decide))
  refine ⟨fun u v ↦ ?_, ⟨c2⟩⟩
  have hreach (z : ({0, 1, 2, 3, 4, 7} : Set (Fin 8))) :
      (fig1Graph.induce {0, 1, 2, 3, 4, 7}).Reachable c2 z := by
    rcases z with ⟨z, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact h10
    · exact Adj.reachable (by decide)
    · exact .refl c2
    · exact Adj.reachable (by decide)
    · exact h14
    · exact h14.trans (Adj.reachable (v := c7) (by decide))
  exact (hreach u).symm.trans (hreach v)

private lemma connected_induce_fig1_iter2_compl :
    (fig1Graph.induce (fig1Verts2 \ fig1Atom2)).Connected := by
  have hEq : fig1Verts2 \ fig1Atom2 = ({0, 1, 2, 3} : Set (Fin 8)) := by
    ext w; simp only [Set.mem_sdiff, fig1Verts2_def, fig1Atom2_def]; fin_cases w <;> decide
  rw [hEq, connected_iff]
  let c1 : ({0, 1, 2, 3} : Set (Fin 8)) := ⟨1, by simp⟩
  let c2 : ({0, 1, 2, 3} : Set (Fin 8)) := ⟨2, by simp⟩
  let c3 : ({0, 1, 2, 3} : Set (Fin 8)) := ⟨3, by simp⟩
  refine ⟨fun u v ↦ ?_, ⟨c1⟩⟩
  have hreach (z : ({0, 1, 2, 3} : Set (Fin 8))) :
      (fig1Graph.induce {0, 1, 2, 3}).Reachable c1 z := by
    rcases z with ⟨z, rfl | rfl | rfl | rfl⟩
    · exact Adj.reachable (by decide)
    · exact .refl c1
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := c2) (by decide)).trans (Adj.reachable (v := c3) (by decide))
  exact (hreach u).symm.trans (hreach v)

private lemma connected_induce_fig1_iter3_compl :
    (fig1Graph.induce (fig1Verts3 \ fig1Atom3)).Connected := by
  have hEq : fig1Verts3 \ fig1Atom3 = fig1Atom5 := by
    ext w; simp only [Set.mem_sdiff, fig1Verts3_def, fig1Atom3_def, fig1Atom5_def]
    fin_cases w <;> decide
  rw [hEq]
  exact (isPrimeSubgraph_of_isClique isClique_fig1Atom5 ⟨0, by simp [fig1Atom5_def]⟩).connected

private lemma connected_induce_fig1_iter4_compl :
    (fig1Graph.induce (fig1Verts4 \ fig1Atom4)).Connected := by
  have hEq : fig1Verts4 \ fig1Atom4 = ({0} : Set (Fin 8)) := by
    ext w; simp only [Set.mem_sdiff, fig1Verts4_def, fig1Atom4_def]; fin_cases w <;> decide
  rw [hEq]
  exact (isPrimeSubgraph_of_isClique (Set.pairwise_singleton 0 fig1Graph.Adj) ⟨0, rfl⟩).connected

/-- In Iteration 1 on `fig1Graph`, the complement `fig1Verts1 \ fig1Atom1` has a single connected
component equal to `fig1Verts1 \ fig1Atom1` itself. -/
theorem isConnectedComponentOf_fig1_iter1_compl {M : Set (Fin 8)} :
    IsConnectedComponentOf fig1Graph (fig1Verts1 \ fig1Atom1) M ↔
      M = fig1Verts1 \ fig1Atom1 :=
  isConnectedComponentOf_iff_eq_self_of_connected connected_induce_fig1_iter1_compl

/-- In Iteration 2 on `fig1Graph`, the complement `fig1Verts2 \ fig1Atom2` has a single connected
component equal to `fig1Verts2 \ fig1Atom2` itself. -/
theorem isConnectedComponentOf_fig1_iter2_compl {M : Set (Fin 8)} :
    IsConnectedComponentOf fig1Graph (fig1Verts2 \ fig1Atom2) M ↔
      M = fig1Verts2 \ fig1Atom2 :=
  isConnectedComponentOf_iff_eq_self_of_connected connected_induce_fig1_iter2_compl

/-- In Iteration 3 on `fig1Graph`, the complement `fig1Verts3 \ fig1Atom3` has a single connected
component equal to `fig1Verts3 \ fig1Atom3` itself. -/
theorem isConnectedComponentOf_fig1_iter3_compl {M : Set (Fin 8)} :
    IsConnectedComponentOf fig1Graph (fig1Verts3 \ fig1Atom3) M ↔
      M = fig1Verts3 \ fig1Atom3 :=
  isConnectedComponentOf_iff_eq_self_of_connected connected_induce_fig1_iter3_compl

/-- In Iteration 4 on `fig1Graph`, the complement `fig1Verts4 \ fig1Atom4` has a single connected
component equal to `fig1Verts4 \ fig1Atom4` itself. -/
theorem isConnectedComponentOf_fig1_iter4_compl {M : Set (Fin 8)} :
    IsConnectedComponentOf fig1Graph (fig1Verts4 \ fig1Atom4) M ↔
      M = fig1Verts4 \ fig1Atom4 :=
  isConnectedComponentOf_iff_eq_self_of_connected connected_induce_fig1_iter4_compl

private lemma connected_induce_fig1_347 :
    (fig1Graph.induce ({3, 4, 7} : Set (Fin 8))).Connected := by
  rw [connected_iff]
  let c3 : ({3, 4, 7} : Set (Fin 8)) := ⟨3, by simp⟩
  let c4 : ({3, 4, 7} : Set (Fin 8)) := ⟨4, by simp⟩
  let c7 : ({3, 4, 7} : Set (Fin 8)) := ⟨7, by simp⟩
  refine ⟨fun u v ↦ ?_, ⟨c4⟩⟩
  have hreach (z : ({3, 4, 7} : Set (Fin 8))) :
      (fig1Graph.induce {3, 4, 7}).Reachable c4 z := by
    rcases z with ⟨z, rfl | rfl | rfl⟩
    · exact Adj.reachable (v := c3) (by decide)
    · exact .refl c4
    · exact Adj.reachable (v := c7) (by decide)
  exact (hreach u).symm.trans (hreach v)

/-- The singleton `{5}` (`{r}`) is a clique minimal separator of `fig1Graph`. -/
theorem isCliqueMinimalSeparator_fig1_r :
    IsCliqueMinimalSeparator fig1Graph ({5} : Set (Fin 8)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      Set.pairwise_singleton 5 fig1Graph.Adj⟩
  refine ⟨{6}, fig1Verts1 \ fig1Atom1,
    isConnectedComponentOf_singleton (by decide)
      (by intro y hy; revert hy; fin_cases y <;> decide), ?_,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by ext w; simp only [mem_externalNeighborSet_iff', Set.mem_sdiff, fig1Verts1_def,
         fig1Atom1_def]; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu
       simp only [Set.mem_sdiff, fig1Verts1_def, fig1Atom1_def]; fin_cases u <;> decide⟩
  refine isConnectedComponentOf_iff.mpr
    ⟨by intro u hu; revert hu; simp only [Set.mem_sdiff, fig1Verts1_def, fig1Atom1_def]
        fin_cases u <;> decide, connected_induce_fig1_iter1_compl, ?_⟩
  intro u hu v hv; revert hu hv
  simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Verts1_def, fig1Atom1_def]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge `{4, 5}` (`{b, r}`) is a clique minimal separator of `fig1Graph`. -/
theorem isCliqueMinimalSeparator_fig1_br :
    IsCliqueMinimalSeparator fig1Graph ({4, 5} : Set (Fin 8)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      by intro u hu v hv; revert hu hv; fin_cases u <;> fin_cases v <;> decide⟩
  refine ⟨{7}, fig1Verts2 \ fig1Atom2,
    isConnectedComponentOf_singleton (by decide)
      (by intro y hy; revert hy; fin_cases y <;> decide), ?_,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by ext w; simp only [mem_externalNeighborSet_iff', Set.mem_sdiff, fig1Verts2_def,
         fig1Atom2_def]; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu
       simp only [Set.mem_sdiff, fig1Verts2_def, fig1Atom2_def]; fin_cases u <;> decide⟩
  refine isConnectedComponentOf_iff.mpr
    ⟨by intro u hu; revert hu; simp only [Set.mem_sdiff, fig1Verts2_def, fig1Atom2_def]
        fin_cases u <;> decide, connected_induce_fig1_iter2_compl, ?_⟩
  intro u hu v hv; revert hu hv
  simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Verts2_def, fig1Atom2_def]
  fin_cases u <;> fin_cases v <;> decide

/-- The edge `{2, 5}` (`{l, r}`) is a clique minimal separator of `fig1Graph`. -/
theorem isCliqueMinimalSeparator_fig1_lr :
    IsCliqueMinimalSeparator fig1Graph ({2, 5} : Set (Fin 8)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      by intro u hu v hv; revert hu hv; fin_cases u <;> fin_cases v <;> decide⟩
  refine ⟨fig1Verts3 \ fig1Atom3, {3, 4, 7}, ?_, ?_,
    by ext w; simp only [mem_externalNeighborSet_iff', Set.mem_sdiff, fig1Verts3_def,
         fig1Atom3_def]; fin_cases w <;> decide,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu
       simp only [Set.mem_sdiff, fig1Verts3_def, fig1Atom3_def]; fin_cases u <;> decide⟩
  · refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; simp only [Set.mem_sdiff, fig1Verts3_def, fig1Atom3_def]
          fin_cases u <;> decide, connected_induce_fig1_iter3_compl, ?_⟩
    intro u hu v hv; revert hu hv
    simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Verts3_def, fig1Atom3_def]
    fin_cases u <;> fin_cases v <;> decide
  · refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; fin_cases u <;> decide, connected_induce_fig1_347, ?_⟩
    intro u hu v hv; revert hu hv; simp only [Set.mem_sdiff, Set.mem_compl_iff]
    fin_cases u <;> fin_cases v <;> decide

/-- The singleton `{1}` (`{t}`) is a clique minimal separator of `fig1Graph`. -/
theorem isCliqueMinimalSeparator_fig1_t :
    IsCliqueMinimalSeparator fig1Graph ({1} : Set (Fin 8)) := by
  refine isCliqueMinimalSeparator_iff.mpr
    ⟨isMinimalSeparator_iff_exists_isConnectedComponentOf_externalNeighborSet_eq.mpr ?_,
      Set.pairwise_singleton 1 fig1Graph.Adj⟩
  refine ⟨fig1Verts4 \ fig1Atom4, {2, 3, 4, 5, 6, 7}, ?_, ?_,
    by ext w; simp only [mem_externalNeighborSet_iff', Set.mem_sdiff, fig1Verts4_def,
         fig1Atom4_def]; fin_cases w <;> decide,
    by ext w; simp only [mem_externalNeighborSet_iff']; fin_cases w <;> decide,
    by rw [Set.disjoint_left]; intro u hu; revert hu
       simp only [Set.mem_sdiff, fig1Verts4_def, fig1Atom4_def]; fin_cases u <;> decide⟩
  · refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; simp only [Set.mem_sdiff, fig1Verts4_def, fig1Atom4_def]
          fin_cases u <;> decide, connected_induce_fig1_iter4_compl, ?_⟩
    intro u hu v hv; revert hu hv
    simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Verts4_def, fig1Atom4_def]
    fin_cases u <;> fin_cases v <;> decide
  · refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; fin_cases u <;> decide, ?_, ?_⟩
    · rw [connected_iff]
      let c2 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨2, by simp⟩
      let c3 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨3, by simp⟩
      let c4 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨4, by simp⟩
      let c5 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨5, by simp⟩
      let c6 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨6, by simp⟩
      let c7 : ({2, 3, 4, 5, 6, 7} : Set (Fin 8)) := ⟨7, by simp⟩
      refine ⟨fun u v ↦ ?_, ⟨c5⟩⟩
      have hreach (z : ({2, 3, 4, 5, 6, 7} : Set (Fin 8))) :
          (fig1Graph.induce {2, 3, 4, 5, 6, 7}).Reachable c5 z := by
        rcases z with ⟨z, rfl | rfl | rfl | rfl | rfl | rfl⟩
        · exact Adj.reachable (v := c2) (by decide)
        · exact (Adj.reachable (v := c2) (by decide)).trans
            (Adj.reachable (v := c3) (by decide))
        · exact Adj.reachable (v := c4) (by decide)
        · exact .refl c5
        · exact Adj.reachable (v := c6) (by decide)
        · exact Adj.reachable (v := c7) (by decide)
      exact (hreach u).symm.trans (hreach v)
    · intro u hu v hv; revert hu hv; simp only [Set.mem_sdiff, Set.mem_compl_iff]
      fin_cases u <;> fin_cases v <;> decide

/-- The set `fig1Atom1 = {5, 6}` (`{x, r}`) is an atom of `fig1Graph`. -/
theorem isAtom_fig1Atom1 : IsAtom fig1Graph fig1Atom1 :=
  isAtom_of_isClique_of_closedNeighborSet_subset isClique_fig1Atom1
    fig1_iter1_closedNeighborSet.subset

/-- The set `fig1Atom2 = {4, 5, 7}` (`{d, r, b}`) is an atom of `fig1Graph`. -/
theorem isAtom_fig1Atom2 : IsAtom fig1Graph fig1Atom2 := by
  refine isAtom_of_isClique_of_closedNeighborSet_subset (v := 7) isClique_fig1Atom2 ?_
  intro w hw; revert hw; simp only [SimpleGraph.mem_closedNeighborSet, fig1Atom2_def]
  fin_cases w <;> decide

private lemma isConvexSubgraph_fig1Atom3 : IsConvexSubgraph fig1Graph fig1Atom3 := by
  rw [isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique]
  intro M hM
  obtain ⟨x, hxM⟩ := hM.nonempty
  have hxC : x ∈ fig1Atom3ᶜ := hM.subset hxM
  have hcomp01 : IsConnectedComponentOf fig1Graph fig1Atom3ᶜ {0, 1} := by
    refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; simp only [Set.mem_compl_iff, fig1Atom3_def]
          fin_cases u <;> decide,
        (isPrimeSubgraph_of_isClique isClique_fig1Atom5 ⟨0, by simp [fig1Atom5_def]⟩).connected, ?_⟩
    intro u hu v hv; revert hu hv
    simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Atom3_def]
    fin_cases u <;> fin_cases v <;> decide
  have hcomp6 : IsConnectedComponentOf fig1Graph fig1Atom3ᶜ {6} :=
    isConnectedComponentOf_singleton (by simp [fig1Atom3_def])
      (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig1Atom3_def]
          fin_cases y <;> decide)
  have hcomp7 : IsConnectedComponentOf fig1Graph fig1Atom3ᶜ {7} :=
    isConnectedComponentOf_singleton (by simp [fig1Atom3_def])
      (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig1Atom3_def]
          fin_cases y <;> decide)
  have hcases : x ∈ ({0, 1} : Set (Fin 8)) ∨ x ∈ ({6} : Set (Fin 8)) ∨
      x ∈ ({7} : Set (Fin 8)) := by
    revert hxC; simp only [Set.mem_compl_iff, fig1Atom3_def]; fin_cases x <;> decide
  rcases hcases with hx01 | hx6 | hx7
  · rw [hM.eq_of_mem hcomp01 hxM hx01]
    intro u hu v hv; revert hu hv; simp only [mem_externalNeighborSet_iff']
    fin_cases u <;> fin_cases v <;> decide
  · rw [hM.eq_of_mem hcomp6 hxM hx6]
    intro u hu v hv; revert hu hv; simp only [mem_externalNeighborSet_iff']
    fin_cases u <;> fin_cases v <;> decide
  · rw [hM.eq_of_mem hcomp7 hxM hx7]
    intro u hu v hv; revert hu hv; simp only [mem_externalNeighborSet_iff']
    fin_cases u <;> fin_cases v <;> decide

/-- The set `fig1Atom3 = {2, 3, 4, 5}` (`{b, r, s, l}`) is an atom of `fig1Graph`. -/
theorem isAtom_fig1Atom3 : IsAtom fig1Graph fig1Atom3 := by
  have hprime : IsPrimeSubgraph fig1Graph fig1Atom3 := by
    rw [fig1Atom3_def]
    exact isPrimeSubgraph_four_cycle (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  refine isAtom_iff.mpr ⟨hprime, fun H' hH' hsub ↦ ?_⟩
  by_contra hne
  have hv : fig1Graph.closedNeighborSet 3 ⊆ fig1Atom3 := by
    intro w hw; revert hw; simp only [SimpleGraph.mem_closedNeighborSet, fig1Atom3_def]
    fin_cases w <;> decide
  exact hH'.not_hasCliqueMinimalSeparatorIn
    (hasCliqueMinimalSeparatorIn_of_isConvexSubgraph_of_ssubset
      isConvexSubgraph_fig1Atom3 hv (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩))

/-- The set `fig1Atom4 = {1, 2, 5}` (`{r, t, l}`) is an atom of `fig1Graph`. -/
theorem isAtom_fig1Atom4 : IsAtom fig1Graph fig1Atom4 := by
  have hprime : IsPrimeSubgraph fig1Graph fig1Atom4 :=
    isPrimeSubgraph_of_isClique isClique_fig1Atom4 ⟨1, by simp [fig1Atom4_def]⟩
  refine isAtom_iff.mpr ⟨hprime, fun H' hH' hsub ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hxH', hx4⟩ :=
    Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
  have hcases : x ∈ ({0} : Set (Fin 8)) ∨ x ∈ ({6} : Set (Fin 8)) ∨
      x ∈ ({3, 4, 7} : Set (Fin 8)) := by
    revert hx4; simp only [fig1Atom4_def]; fin_cases x <;> decide
  have hcomp0 : IsConnectedComponentOf fig1Graph fig1Atom4ᶜ {0} :=
    isConnectedComponentOf_singleton (by simp [fig1Atom4_def])
      (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig1Atom4_def]
          fin_cases y <;> decide)
  have hcomp6 : IsConnectedComponentOf fig1Graph fig1Atom4ᶜ {6} :=
    isConnectedComponentOf_singleton (by simp [fig1Atom4_def])
      (by intro y hy; revert hy; simp only [Set.mem_compl_iff, fig1Atom4_def]
          fin_cases y <;> decide)
  have hcomp347 : IsConnectedComponentOf fig1Graph fig1Atom4ᶜ {3, 4, 7} := by
    refine isConnectedComponentOf_iff.mpr
      ⟨by intro u hu; revert hu; simp only [Set.mem_compl_iff, fig1Atom4_def]
          fin_cases u <;> decide, connected_induce_fig1_347, ?_⟩
    intro u hu v hv; revert hu hv
    simp only [Set.mem_sdiff, Set.mem_compl_iff, fig1Atom4_def]
    fin_cases u <;> fin_cases v <;> decide
  let M := connectedComponentOf fig1Graph fig1Atom4ᶜ x hx4
  have hM : IsConnectedComponentOf fig1Graph fig1Atom4ᶜ M :=
    isConnectedComponentOf_connectedComponentOf fig1Graph fig1Atom4ᶜ hx4
  have hxM : x ∈ M := self_mem_connectedComponentOf fig1Graph fig1Atom4ᶜ hx4
  have hex : ∃ v ∈ fig1Atom4, v ∉ fig1Graph.externalNeighborSet M := by
    rcases hcases with hx0 | hx6 | hx347
    · rw [hM.eq_of_mem hcomp0 hxM hx0]
      exact ⟨5, by simp [fig1Atom4_def], by simp only [mem_externalNeighborSet_iff']; decide⟩
    · rw [hM.eq_of_mem hcomp6 hxM hx6]
      exact ⟨1, by simp [fig1Atom4_def], by simp only [mem_externalNeighborSet_iff']; decide⟩
    · rw [hM.eq_of_mem hcomp347 hxM hx347]
      exact ⟨1, by simp [fig1Atom4_def], by simp only [mem_externalNeighborSet_iff']; decide⟩
  obtain ⟨v, hv4, hvS⟩ := hex
  have hvH' : v ∈ H' := hsub hv4
  let S := fig1Graph.externalNeighborSet M
  have hS_clique : fig1Graph.IsClique S :=
    (isConvexSubgraph_iff_forall_isConnectedComponentOf_isClique.mp
      (IsClique.isConvexSubgraph isClique_fig1Atom4)) M hM
  have hxS : x ∉ S := fun hxS ↦ hM.subset hxM (hM.externalNeighborSet_subset hxS)
  let S₀ : Set H' := Subtype.val ⁻¹' S
  have hsep₀ : (fig1Graph.induce H').IsVertexSep ⟨x, hxH'⟩ ⟨v, hvH'⟩ S₀ := by
    refine SimpleGraph.isVertexSep_iff.mpr ⟨hxS, hvS, fun p ↦ ?_⟩
    by_contra! hp
    let pG : fig1Graph.Walk x v := p.map (Embedding.induce H').toHom
    have hpG : ∀ w ∈ pG.support, w ∉ S := by
      intro w hw
      have hw_map : w ∈ (p.map (Embedding.induce H').toHom).support := hw
      rw [Walk.support_map, List.mem_map] at hw_map
      obtain ⟨z, hz, rfl⟩ := hw_map
      exact hp z hz
    have hstay : ∀ {a b : Fin 8} (q : fig1Graph.Walk a b),
        a ∈ M → (∀ w ∈ q.support, w ∉ S) → b ∈ M := by
      intro a b q
      induction q with
      | nil => exact fun ha _ ↦ ha
      | @cons a c b hadj_ac r ih =>
        intro haM hq
        have hcM : c ∈ M := by
          by_contra hcnotM
          exact hq c (by simp) (mem_externalNeighborSet_iff'.mpr ⟨hcnotM, a, haM, hadj_ac⟩)
        exact ih hcM fun w hw ↦ hq w (List.mem_cons_of_mem a hw)
    exact hM.subset (hstay pG hxM hpG) hv4
  obtain ⟨S', hS'sub, hS'min⟩ :=
    (fig1Graph.induce H').exists_subset_isMinVertexSep (Set.toFinite S₀) hsep₀
  exact hH'.not_hasCliqueMinimalSeparatorIn (hasCliqueMinimalSeparatorIn_iff.mpr
    ⟨S', isCliqueMinimalSeparator_iff.mpr
      ⟨SimpleGraph.isMinimalSeparator_iff.mpr ⟨⟨x, hxH'⟩, ⟨v, hvH'⟩, hS'min⟩,
        fun _ ha _ hb hab ↦ hS_clique (hS'sub ha) (hS'sub hb) (Subtype.coe_ne_coe.mpr hab)⟩⟩)

/-- The set `fig1Atom5 = {0, 1}` (`{a, t}`) is an atom of `fig1Graph`. -/
theorem isAtom_fig1Atom5 : IsAtom fig1Graph fig1Atom5 := by
  refine isAtom_of_isClique_of_closedNeighborSet_subset (v := 0) isClique_fig1Atom5 ?_
  intro w hw; revert hw; simp only [SimpleGraph.mem_closedNeighborSet, fig1Atom5_def]
  fin_cases w <;> decide

/-- Executing `rdaTraceAux` on `fig1Graph` with ordering `fig1Alpha` from `Set.univ` produces the
exact five-atom sequence `[fig1Atom1, fig1Atom2, fig1Atom3, fig1Atom4, fig1Atom5]`. -/
theorem fig1_rdaTraceAux :
    rdaTraceAux fig1Graph fig1Alpha Set.univ [] =
      [fig1Atom1, fig1Atom2, fig1Atom3, fig1Atom4, fig1Atom5] := by
  have hinj : Function.Injective fig1Alpha := isMCSOrdering_fig1.isNodeOrdering.injective
  rw [rdaTraceAux_univ_step hinj fig1_iter1_argmin.2 fig1_iter1_convexHull fig1_iter1_update]
  rw [rdaTraceAux_step_add hinj fig1_iter2_argmin.1 fig1_iter2_argmin.2
    fig1_iter2_convexHull fig1_iter2_update]
  · rw [rdaTraceAux_step_add hinj fig1_iter3_argmin.1 fig1_iter3_argmin.2
      fig1_iter3_convexHull fig1_iter3_update]
    · rw [rdaTraceAux_step_add hinj fig1_iter4_argmin.1 fig1_iter4_argmin.2
        fig1_iter4_convexHull fig1_iter4_update]
      · rw [rdaTraceAux_step_add hinj fig1_iter5_argmin.1 fig1_iter5_argmin.2
          fig1_iter5_convexHull fig1_iter5_update]
        · rw [rdaTraceAux_of_not_nonempty fig1Alpha Set.not_nonempty_empty]
          rfl
        · intro W hW
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hW
          rcases hW with ((rfl | rfl) | rfl) | rfl <;>
            exact not_subset_of_mem_of_notMem (x := 0) (by simp [fig1Atom5_def])
              (by simp [fig1Atom1_def, fig1Atom2_def, fig1Atom3_def, fig1Atom4_def])
      · intro W hW
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hW
        rcases hW with (rfl | rfl) | rfl <;>
          exact not_subset_of_mem_of_notMem (x := 1) (by simp [fig1Atom4_def])
            (by simp [fig1Atom1_def, fig1Atom2_def, fig1Atom3_def])
    · intro W hW
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl <;>
        exact not_subset_of_mem_of_notMem (x := 2) (by simp [fig1Atom3_def])
          (by simp [fig1Atom1_def, fig1Atom2_def])
  · intro W hW
    simp only [List.mem_singleton] at hW
    subst hW
    exact not_subset_of_mem_of_notMem (x := 7) (by simp [fig1Atom2_def]) (by simp [fig1Atom1_def])

/-- The Recursive Decomposition Algorithm (RDA) on `fig1Graph` with ordering `fig1Alpha` returns
$\mathcal{U}_G = \{\{x, r\}, \{d, r, b\}, \{b, r, s, l\}, \{r, t, l\}, \{a, t\}\}$. -/
theorem fig1_rdaAtoms :
    rdaAtoms fig1Graph fig1Alpha =
      {fig1Atom1, fig1Atom2, fig1Atom3, fig1Atom4, fig1Atom5} := by
  ext H
  simp [rdaAtoms_def, fig1_rdaTraceAux]

/-- The Parallel Recursive Decomposition Algorithm (PRDA) on `fig1Graph` with ordering `fig1Alpha`
returns `{fig1Atom1, fig1Atom2, fig1Atom3, fig1Atom4, fig1Atom5}`. -/
theorem fig1_prdaAtoms :
    prdaAtoms fig1Graph fig1Alpha =
      {fig1Atom1, fig1Atom2, fig1Atom3, fig1Atom4, fig1Atom5} := by
  rw [prdaAtoms_eq_rdaAtoms isMCSOrdering_fig1, fig1_rdaAtoms]

/-- Exhaustive classification of the atoms of `fig1Graph`: a subset `H ⊆ Fin 8` is an atom of
`fig1Graph` if and only if `H` is one of `fig1Atom1`, `fig1Atom2`, `fig1Atom3`, `fig1Atom4`, or
`fig1Atom5`. -/
theorem isAtom_fig1Graph_iff {H : Set (Fin 8)} :
    IsAtom fig1Graph H ↔
      H = fig1Atom1 ∨ H = fig1Atom2 ∨ H = fig1Atom3 ∨
        H = fig1Atom4 ∨ H = fig1Atom5 := by
  rw [← thm_rda_atoms isMCSOrdering_fig1 H, fig1_rdaAtoms]
  simp

end EightVertexExampleAtoms

end Papers.arxiv_2602_19189
