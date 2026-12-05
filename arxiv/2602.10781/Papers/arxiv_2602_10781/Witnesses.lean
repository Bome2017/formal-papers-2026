module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Christian Schulz,
   Darren Strash, Antonie Wagner, "Data Reductions for the Strong Maximum Independent Set
   Problem in Hypergraphs", arXiv:2602.10781, https://arxiv.org/abs/2602.10781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10781.Defs
public import Papers.arxiv_2602_10781.Formulations
public import Papers.arxiv_2602_10781.BasicReductions
public import Papers.arxiv_2602_10781.StructuralReductions

import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Witnesses and Sharpness Results

This module provides unconditional, non-degenerate intended-domain witnesses (all with `≥ 3`
vertices and genuine hyperedges) certifying non-vacuity and hypothesis sharpness across all
main definitions, formulations, and nine data reduction rules of `arXiv:2602.10781`:

- **Weak vs. strong MIS separation (`main.tex:504`)**: `weakVsStrong_separation` on a `3`-edge
  hypergraph (`Fin 3`), where the complement of a minimum hitting set is a weak MIS but not a
  strong independent set.
- **Reduction 2 distinctness sharpness (`main.tex:616, 620`)**: `edgeDomination_self_counterexample`
  showing that dropping `e₁ ≠ e₂` breaks `α(H) = α(H - e₁)`.
- **Reduction 5 (Twins) witness with unequal twin degrees (`main.tex:654, 659-680`)**:
  `twinsWitnessHypergraph` on `Fin 5`, where `T = {0, 1}` is a twin set with `d(0) = 2 ≠ 3 = d(1)`
  and `δ_T = 2 ≤ |T|`; plus `twins_lt_minDegree_sharpness` (`main.tex:678`) showing failure when
  `|T| < δ_T`.
- **Reduction 6 (Sunflower) witness (`main.tex:686-702`)**: `sunflowerWitnessHypergraph` on `Fin 4`
  with a `2`-sunflower of `3`-edges and a `2`-vertex core `C = {0, 1}`.
- **Reduction 7 (Simplicial Vertex) witness (`main.tex:709-731`)**: `simplicialWitnessHypergraph`
  on `Fin 5`, where vertex `0` has degree `2` (not reducible by Degree-One) and a `3`-clique
  neighborhood `{1, 2, 3}`.
- **Reduction 8 (Vertex Domination) witness (`main.tex:737-748`)**: `dominationWitnessHypergraph`
  on `Fin 4` where `0` dominates `1`.
- **Reduction 9 (Unconfined) two-step witness (`main.tex:756-785`)**: `unconfinedWitnessHypergraph`
  on `Fin 5`, where vertex `0` is not dominated by any neighbor yet is proved unconfined via a
  genuine step 2(c) extension `{0} → {0, 3}` followed by step 2(a).
- **Combined witness for Reductions 1–4, Lemma 1, ILP/Dual, and `ReductionSeq`**:
  `basicRulesWitnessHypergraph` on `Fin 4`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_10781

/-- Helper constructor for concrete finite multi-hypergraphs over `Fin n` and `Fin m`. -/
private def mkFinHypergraph {n m : ℕ} (edges : Fin m → Finset (Fin n)) :
    MultiHypergraph (Fin n) (Fin m) where
  verts := Finset.univ
  edges := Finset.univ
  inc := edges
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

section WeakVsStrongAndEdgeSharpness

/-- The single `3`-edge hypergraph on `Fin 3` with edge `{0, 1, 2}`. -/
def singleTripleHypergraph : MultiHypergraph (Fin 3) (Fin 1) :=
  mkFinHypergraph fun _ ↦ {0, 1, 2}

/-- **Weak vs. strong MIS separation (`main.tex:504`)**: on `singleTripleHypergraph`, `{0}` is a
minimum hitting set whose complement `{1, 2}` is a weak MIS, yet `{1, 2}` is not a strong
independent set (`α = 1`). -/
theorem weakVsStrong_separation :
    IsMinHittingSet singleTripleHypergraph {0} ∧
      IsWeakMIS singleTripleHypergraph (singleTripleHypergraph.verts \ {0}) ∧
      ¬ IsStrongIndepSet singleTripleHypergraph (singleTripleHypergraph.verts \ {0}) ∧
      strongIndepNum singleTripleHypergraph = 1 := by
  have hhit : IsHittingSet singleTripleHypergraph {0} :=
    isHittingSet_iff.mpr ⟨Finset.subset_univ _, fun e _ ↦ by
      fin_cases e; exact ⟨0, by decide, by decide⟩⟩
  have hmin : IsMinHittingSet singleTripleHypergraph {0} := by
    rw [isMinHittingSet_iff]
    refine ⟨hhit, fun T hT ↦ ?_⟩
    obtain ⟨v, -, hvT⟩ := (isHittingSet_iff.mp hT).2 0 (Finset.mem_univ 0)
    exact Finset.one_le_card.mpr ⟨v, hvT⟩
  have hweak : IsWeakMIS singleTripleHypergraph (singleTripleHypergraph.verts \ {0}) :=
    (isMinHittingSet_iff_isWeakMIS_sdiff (Finset.subset_univ _)).mp hmin
  have hnot_strong : ¬ IsStrongIndepSet singleTripleHypergraph
      (singleTripleHypergraph.verts \ {0}) := by
    intro hS
    have h12 : (1 : Fin 3) = 2 :=
      hS.eq_of_mem_inc (Finset.mem_univ (0 : Fin 1))
        (by decide) (by decide) (by decide) (by decide)
    exact absurd h12 (by decide)
  have hα : strongIndepNum singleTripleHypergraph = 1 := by
    refine le_antisymm ?_ ?_
    · rw [strongIndepNum_le_iff]
      intro I hI
      have h1 : #(I ∩ singleTripleHypergraph.inc (0 : Fin 1)) ≤ 1 :=
        hI.card_inter_inc_le_one (Finset.mem_univ 0)
      have hsub : I ∩ singleTripleHypergraph.inc (0 : Fin 1) = I := by
        ext x
        simp only [Finset.mem_inter, and_iff_left_iff_imp]
        intro _
        fin_cases x <;> decide
      rwa [hsub] at h1
    · have h0 : IsStrongIndepSet singleTripleHypergraph {0} :=
        singleton_isStrongIndepSet (Finset.mem_univ 0)
      simpa using h0.card_le_strongIndepNum
  exact ⟨hmin, hweak, hnot_strong, hα⟩

/-- **Reduction 2 distinctness sharpness (`main.tex:616, 620`)**: if `e₁ = e₂` is permitted in
Reduction 2 (Edge Domination), deleting `e₁` from `singleTripleHypergraph` strictly increases `α`
from `1` to `3`. -/
theorem edgeDomination_self_counterexample :
    (0 : Fin 1) ∈ singleTripleHypergraph.edges ∧
      singleTripleHypergraph.inc 0 ⊆ singleTripleHypergraph.inc 0 ∧
      strongIndepNum singleTripleHypergraph = 1 ∧
      strongIndepNum (deleteEdge singleTripleHypergraph 0) = 3 := by
  have hα1 : strongIndepNum singleTripleHypergraph = 1 := weakVsStrong_separation.2.2.2
  have hα3 : strongIndepNum (deleteEdge singleTripleHypergraph 0) = 3 := by
    refine le_antisymm ?_ ?_
    · calc
        strongIndepNum (deleteEdge singleTripleHypergraph 0)
            ≤ #(deleteEdge singleTripleHypergraph 0).verts :=
              strongIndepNum_le_card_verts _
        _ = 3 := by rw [deleteEdge_verts]; decide
    · have huniv : IsStrongIndepSet (deleteEdge singleTripleHypergraph 0) Finset.univ := by
        rw [isStrongIndepSet_iff]
        refine ⟨by rw [deleteEdge_verts]; exact Finset.Subset.rfl, fun e he ↦ ?_⟩
        exfalso
        exact (mem_deleteEdge_edges_iff.mp he).2 (Subsingleton.elim e 0)
      have := huniv.card_le_strongIndepNum
      simpa using this
  exact ⟨Finset.mem_univ 0, Finset.Subset.rfl, hα1, hα3⟩

end WeakVsStrongAndEdgeSharpness

section TwinsWitness

/-- A `5`-vertex, `5`-edge hypergraph witnessing Reduction 5 (Twins) with unequal twin degrees
(`main.tex:654, 659-680`): `T = {0, 1}` has common neighborhood `{2, 3, 4}`, `d(0) = 2 ≠ 3 = d(1)`,
and `δ_T = 2 ≤ |T|`. -/
def twinsWitnessHypergraph : MultiHypergraph (Fin 5) (Fin 5) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 2, 3}
    | ⟨1, _⟩ => {0, 4}
    | ⟨2, _⟩ => {1, 2}
    | ⟨3, _⟩ => {1, 3}
    | ⟨4, _⟩ => {1, 4}

/-- Unconditional non-degenerate witness for Reduction 5 (Twins), exhibiting unequal twin degrees
`d(0) = 2` and `d(1) = 3` (`main.tex:654`) together with exact application of `reduction_twins`. -/
theorem twins_nonvacuity_witness :
    ∃ (T : Finset (Fin 5)) (hne : T.Nonempty),
      IsTwinSet twinsWitnessHypergraph T ∧
      twinsWitnessHypergraph.degree 0 = 2 ∧
      twinsWitnessHypergraph.degree 1 = 3 ∧
      minDegreeOn twinsWitnessHypergraph T hne = 2 ∧
      minDegreeOn twinsWitnessHypergraph T hne ≤ #T ∧
      strongIndepNum twinsWitnessHypergraph = 2 := by
  let T : Finset (Fin 5) := {0, 1}
  have hne : T.Nonempty := ⟨0, by decide⟩
  have hinc0 : twinsWitnessHypergraph.incEdges 0 = {0, 1} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hinc1 : twinsWitnessHypergraph.incEdges 1 = {2, 3, 4} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hd0 : twinsWitnessHypergraph.degree 0 = 2 := by
    rw [MultiHypergraph.degree_def, hinc0]; decide
  have hd1 : twinsWitnessHypergraph.degree 1 = 3 := by
    rw [MultiHypergraph.degree_def, hinc1]; decide
  have hN0 : neighborSet twinsWitnessHypergraph 0 = {2, 3, 4} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hN1 : neighborSet twinsWitnessHypergraph 1 = {2, 3, 4} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hnot01 : ¬ Adj twinsWitnessHypergraph 0 1 := by
    intro h
    have : (1 : Fin 5) ∈ neighborSet twinsWitnessHypergraph 0 := mem_neighborSet_iff.mpr h
    rw [hN0] at this
    exact absurd this (by decide)
  have hT : IsTwinSet twinsWitnessHypergraph T := by
    rw [isTwinSet_iff]
    refine ⟨Finset.subset_univ _, fun s hs t ht hst ↦ ?_⟩
    have hs' : s = 0 ∨ s = 1 := by simpa [T] using hs
    have ht' : t = 0 ∨ t = 1 := by simpa [T] using ht
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact absurd rfl hst
    · exact ⟨hN0.trans hN1.symm, hnot01⟩
    · exact ⟨hN1.trans hN0.symm, fun h ↦ hnot01 h.symm⟩
    · exact absurd rfl hst
  have hmin : minDegreeOn twinsWitnessHypergraph T hne = 2 := by
    obtain ⟨t, ht, hEq⟩ := exists_mem_degree_eq_minDegreeOn twinsWitnessHypergraph T hne
    have hle : minDegreeOn twinsWitnessHypergraph T hne ≤ twinsWitnessHypergraph.degree 0 :=
      minDegreeOn_le_degree twinsWitnessHypergraph hne (show (0 : Fin 5) ∈ T by decide)
    have ht' : t = 0 ∨ t = 1 := by simpa [T] using ht
    rcases ht' with rfl | rfl <;> omega
  have hred := reduction_twins hT hne (by rw [hmin]; decide)
  have hNT : closedNeighborSetOfSet twinsWitnessHypergraph T = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true, mem_closedNeighborSetOfSet_iff]
    fin_cases u
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, mem_neighborSet_iff.mp (hN0 ▸ (by decide))⟩
    · exact Or.inr ⟨0, by decide, mem_neighborSet_iff.mp (hN0 ▸ (by decide))⟩
    · exact Or.inr ⟨0, by decide, mem_neighborSet_iff.mp (hN0 ▸ (by decide))⟩
  have hdel_empty : (deleteVerts twinsWitnessHypergraph
      (closedNeighborSetOfSet twinsWitnessHypergraph T)).verts = ∅ := by
    rw [hNT]
    ext u
    simp [mem_deleteVerts_verts_iff]
  have hα0 : strongIndepNum (deleteVerts twinsWitnessHypergraph
      (closedNeighborSetOfSet twinsWitnessHypergraph T)) = 0 := by
    have hle := strongIndepNum_le_card_verts (deleteVerts twinsWitnessHypergraph
      (closedNeighborSetOfSet twinsWitnessHypergraph T))
    rw [hdel_empty, Finset.card_empty] at hle
    omega
  have hα2 : strongIndepNum twinsWitnessHypergraph = 2 := by
    rw [hred.1, hα0]
    decide
  exact ⟨T, hne, hT, hd0, hd1, hmin, by rw [hmin]; decide, hα2⟩

/-- The `3`-vertex path hypergraph `{{0, 1}, {0, 2}}` used to show sharpness of `|T| ≥ δ_T` in
Reduction 5 (`main.tex:678`). -/
def pathThreeHypergraph : MultiHypergraph (Fin 3) (Fin 2) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2}

/-- **Twins threshold sharpness (`main.tex:678`)**: on `pathThreeHypergraph`, the singleton twin
set `T = {0}` has `|T| = 1 < 2 = δ_T`, and `α(H_{N(T)}) = 2 > |T|`, so `0` belongs to no maximum
strong independent set. -/
theorem twins_lt_minDegree_sharpness :
    let T : Finset (Fin 3) := {0}
    ∃ hne : T.Nonempty,
      IsTwinSet pathThreeHypergraph T ∧ #T < minDegreeOn pathThreeHypergraph T hne ∧
      strongIndepNum (trace pathThreeHypergraph (neighborSetOfSet pathThreeHypergraph T)) = 2 ∧
      ∀ I : Finset (Fin 3), IsMaximumStrongIndepSet pathThreeHypergraph I → (0 : Fin 3) ∉ I := by
  let T : Finset (Fin 3) := {0}
  have hne : T.Nonempty := ⟨0, by decide⟩
  have hT : IsTwinSet pathThreeHypergraph T := by
    rw [isTwinSet_iff]
    refine ⟨Finset.subset_univ _, fun s hs t ht hst ↦ ?_⟩
    rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht] at hst
    exact absurd rfl hst
  have hinc0 : pathThreeHypergraph.incEdges 0 = {0, 1} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hmin : minDegreeOn pathThreeHypergraph T hne = 2 := by
    obtain ⟨t, ht, hEq⟩ := exists_mem_degree_eq_minDegreeOn pathThreeHypergraph T hne
    rw [Finset.mem_singleton.mp ht, MultiHypergraph.degree_def, hinc0] at hEq
    simpa using hEq.symm
  have hN0 : neighborSet pathThreeHypergraph 0 = {1, 2} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hNT : neighborSetOfSet pathThreeHypergraph T = {1, 2} := by
    rw [hT.neighborSetOfSet_eq (Finset.mem_singleton_self 0), hN0]
  have h12_is : IsStrongIndepSet pathThreeHypergraph {1, 2} := by
    rw [isStrongIndepSet_iff]
    decide
  have h12_trace : IsStrongIndepSet
      (trace pathThreeHypergraph (neighborSetOfSet pathThreeHypergraph T)) {1, 2} :=
    isStrongIndepSet_trace_iff.mpr ⟨h12_is, by rw [hNT]⟩
  have hα_trace : strongIndepNum
      (trace pathThreeHypergraph (neighborSetOfSet pathThreeHypergraph T)) = 2 := by
    refine le_antisymm ?_ (by simpa using h12_trace.card_le_strongIndepNum)
    calc
      strongIndepNum (trace pathThreeHypergraph (neighborSetOfSet pathThreeHypergraph T))
          ≤ #(trace pathThreeHypergraph (neighborSetOfSet pathThreeHypergraph T)).verts :=
            strongIndepNum_le_card_verts _
      _ ≤ #(neighborSetOfSet pathThreeHypergraph T) :=
            Finset.card_le_card fun _ hv ↦ (mem_trace_verts_iff.mp hv).2
      _ = 2 := by rw [hNT]; decide
  refine ⟨hne, hT, by rw [hmin]; decide, hα_trace, fun I hImis h0I ↦ ?_⟩
  have hle1 : #I ≤ 1 := by
    have hsub : I ⊆ {0} := by
      intro x hx
      fin_cases x
      · exact Finset.mem_singleton_self 0
      · exfalso
        exact hImis.isStrongIndepSet.not_adj h0I hx
          (mem_neighborSet_iff.mp (hN0 ▸ (by decide)))
      · exfalso
        exact hImis.isStrongIndepSet.not_adj h0I hx
          (mem_neighborSet_iff.mp (hN0 ▸ (by decide)))
    exact (Finset.card_le_card hsub).trans (by decide)
  have hge2 : 2 ≤ #I := by
    have := hImis.le_card h12_is
    simpa using this
  omega

end TwinsWitness

section SunflowerSimplicialDominationWitnesses

/-- A `4`-vertex, `2`-edge hypergraph with `3`-edges `{0, 1, 2}` and `{0, 1, 3}` forming a
`2`-sunflower with `2`-vertex core `{0, 1}` (`main.tex:686-702`). -/
def sunflowerWitnessHypergraph : MultiHypergraph (Fin 4) (Fin 2) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {0, 1, 3}

/-- Unconditional non-degenerate witness for Reduction 6 (Sunflower) and its `Cslib.IsSunflower`
bridge (`main.tex:686-702`). -/
theorem sunflower_nonvacuity_witness :
    IsSunflower sunflowerWitnessHypergraph Finset.univ {0, 1} ∧
      Cslib.IsSunflower (Finset.univ.image sunflowerWitnessHypergraph.inc) {0, 1} ∧
      (∀ u ∈ ({0, 1} : Finset (Fin 4)), ∀ w ∈ ({0, 1} : Finset (Fin 4)),
        sunflowerWitnessHypergraph.incEdges u = sunflowerWitnessHypergraph.incEdges w) ∧
      strongIndepNum sunflowerWitnessHypergraph =
        strongIndepNum
          (deleteVerts sunflowerWitnessHypergraph (({0, 1} : Finset (Fin 4)).erase 0)) := by
  have hS : IsSunflower sunflowerWitnessHypergraph Finset.univ {0, 1} := by
    rw [isSunflower_iff]
    refine ⟨Finset.Subset.rfl, ⟨0, Finset.mem_univ 0⟩, fun x ↦ ?_, fun e₁ _ e₂ _ hne ↦ ?_⟩
    · fin_cases x <;> decide
    · fin_cases e₁ <;> fin_cases e₂ <;> first | exact absurd rfl hne | decide
  have hinc01 : ∀ u ∈ ({0, 1} : Finset (Fin 4)),
      sunflowerWitnessHypergraph.incEdges u = Finset.univ := by
    intro u hu
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    have hu' : u = 0 ∨ u = 1 := by simpa using hu
    rcases hu' with rfl | rfl <;> fin_cases e <;> decide
  have hinc : ∀ u ∈ ({0, 1} : Finset (Fin 4)), ∀ w ∈ ({0, 1} : Finset (Fin 4)),
      sunflowerWitnessHypergraph.incEdges u = sunflowerWitnessHypergraph.incEdges w :=
    fun u hu w hw ↦ (hinc01 u hu).trans (hinc01 w hw).symm
  have hred := reduction_sunflower hS hinc (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
  exact ⟨hS, hS.toCslib, hinc, hred.1⟩

/-- A `5`-vertex, `3`-edge hypergraph witnessing Reduction 7 (Simplicial Vertex) where vertex `0`
has degree `2` (so Degree-One does not apply) and open neighborhood `{1, 2, 3}` forming a
`3`-clique (`main.tex:709-731`). -/
def simplicialWitnessHypergraph : MultiHypergraph (Fin 5) (Fin 3) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {0, 2, 3}
    | ⟨2, _⟩ => {1, 3, 4}

/-- Unconditional non-degenerate witness for Reduction 7 (Simplicial Vertex)
(`main.tex:709-731`). -/
theorem simplicial_nonvacuity_witness :
    simplicialWitnessHypergraph.degree 0 = 2 ∧
      IsSimplicial simplicialWitnessHypergraph 0 ∧
      neighborSet simplicialWitnessHypergraph 0 = {1, 2, 3} ∧
      strongIndepNum simplicialWitnessHypergraph = 2 := by
  have hinc0 : simplicialWitnessHypergraph.incEdges 0 = {0, 1} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hd0 : simplicialWitnessHypergraph.degree 0 = 2 := by
    rw [MultiHypergraph.degree_def, hinc0]; decide
  have hN0 : neighborSet simplicialWitnessHypergraph 0 = {1, 2, 3} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hC : IsClique simplicialWitnessHypergraph {1, 2, 3} := by
    rw [isClique_iff]
    refine ⟨Finset.subset_univ _, fun u hu v hv hne ↦ ?_⟩
    rw [adj_iff]
    have hu' : u = 1 ∨ u = 2 ∨ u = 3 := by simpa using hu
    have hv' : v = 1 ∨ v = 2 ∨ v = 3 := by simpa using hv
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hne, 0, Finset.mem_univ 0, by decide, by decide⟩
    · exact ⟨hne, 2, Finset.mem_univ 2, by decide, by decide⟩
    · exact ⟨hne, 0, Finset.mem_univ 0, by decide, by decide⟩
    · exact absurd rfl hne
    · exact ⟨hne, 1, Finset.mem_univ 1, by decide, by decide⟩
    · exact ⟨hne, 2, Finset.mem_univ 2, by decide, by decide⟩
    · exact ⟨hne, 1, Finset.mem_univ 1, by decide, by decide⟩
    · exact absurd rfl hne
  have hsimp : IsSimplicial simplicialWitnessHypergraph 0 :=
    isSimplicial_iff.mpr ⟨Finset.mem_univ 0, hN0.symm ▸ hC⟩
  have hred := reduction_simplicialVertex (Finset.mem_univ 0) hC hN0
  have hdel_verts : (deleteVerts simplicialWitnessHypergraph
      (insert (0 : Fin 5) {1, 2, 3})).verts = {4} := by
    ext u
    rw [mem_deleteVerts_verts_iff]
    fin_cases u <;> decide
  have hα_del : strongIndepNum (deleteVerts simplicialWitnessHypergraph
      (insert (0 : Fin 5) {1, 2, 3})) = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        strongIndepNum (deleteVerts simplicialWitnessHypergraph (insert (0 : Fin 5) {1, 2, 3}))
            ≤ #(deleteVerts simplicialWitnessHypergraph (insert (0 : Fin 5) {1, 2, 3})).verts :=
              strongIndepNum_le_card_verts _
        _ = 1 := by rw [hdel_verts]; decide
    · have h4 : IsStrongIndepSet (deleteVerts simplicialWitnessHypergraph
          (insert (0 : Fin 5) {1, 2, 3})) {4} :=
        singleton_isStrongIndepSet (by rw [hdel_verts]; decide)
      simpa using h4.card_le_strongIndepNum
  exact ⟨hd0, hsimp, hN0, by rw [hred.1, hα_del]⟩

/-- A `4`-vertex, `2`-edge hypergraph witnessing Reduction 8 (Vertex Domination)
(`main.tex:737-748`): `e₀ = {0, 1, 2}`, `e₁ = {0, 3}`, so `0` dominates `1`. -/
def dominationWitnessHypergraph : MultiHypergraph (Fin 4) (Fin 2) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {0, 3}

/-- Unconditional non-degenerate witness for Reduction 8 (Vertex Domination)
(`main.tex:737-748`). -/
theorem vertexDomination_nonvacuity_witness :
    Dominates dominationWitnessHypergraph 0 1 ∧
      strongIndepNum dominationWitnessHypergraph =
        strongIndepNum (deleteVert dominationWitnessHypergraph 0) := by
  have hadj01 : Adj dominationWitnessHypergraph 0 1 :=
    adj_iff.mpr ⟨by decide, 0, Finset.mem_univ 0, by decide, by decide⟩
  have hsub : closedNeighborSet dominationWitnessHypergraph 1 ⊆
      closedNeighborSet dominationWitnessHypergraph 0 := by
    intro u hu
    rw [mem_closedNeighborSet_iff, adj_iff] at hu ⊢
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact absurd hu (by decide)
  have hdom : Dominates dominationWitnessHypergraph 0 1 := dominates_iff.mpr ⟨hadj01, hsub⟩
  exact ⟨hdom, (reduction_vertexDomination hdom).2.1⟩

end SunflowerSimplicialDominationWitnesses

section UnconfinedAndFrameworkWitnesses

/-- A `5`-vertex, `4`-edge hypergraph witnessing a genuine two-step application of Reduction 9
(Unconfined, `main.tex:756-785`): edges `{0, 1, 2}`, `{1, 3}`, `{2, 4}`, `{3, 4}`. Starting at
`S = {0}`, child `1` forces `w = 3` (`N(1) \ N[{0}] = {3}`) via step 2(c), and then child `2` of
`{0, 3}` has `N(2) \ N[{0, 3}] = ∅` via step 2(a). Moreover `0` does not dominate any neighbor. -/
def unconfinedWitnessHypergraph : MultiHypergraph (Fin 5) (Fin 4) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {1, 3}
    | ⟨2, _⟩ => {2, 4}
    | ⟨3, _⟩ => {3, 4}

/-- Unconditional two-step non-degenerate witness for Reduction 9 (Unconfined), proving `0` is
unconfined via a genuine step 2(c) expansion `{0} → {0, 3}` followed by step 2(a), while no vertex
is dominated by `0` (`main.tex:756-785`). -/
theorem unconfined_twoStep_nonvacuity_witness :
    IsUnconfined unconfinedWitnessHypergraph 0 ∧
      (∀ v : Fin 5, ¬ Dominates unconfinedWitnessHypergraph 0 v) ∧
      strongIndepNum unconfinedWitnessHypergraph =
        strongIndepNum (deleteVert unconfinedWitnessHypergraph 0) := by
  have hN0 : neighborSet unconfinedWitnessHypergraph 0 = {1, 2} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hN1 : neighborSet unconfinedWitnessHypergraph 1 = {0, 2, 3} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hN2 : neighborSet unconfinedWitnessHypergraph 2 = {0, 1, 4} := by
    ext u
    rw [mem_neighborSet_iff, adj_iff]
    fin_cases u <;> decide
  have hchild1 : IsChild unconfinedWitnessHypergraph {0} 1 := by
    rw [isChild_iff, neighborSetOfSet_singleton, hN0, hN1]
    decide
  have hstep1 : neighborSet unconfinedWitnessHypergraph 1 \
      closedNeighborSetOfSet unconfinedWitnessHypergraph {0} = {3} := by
    rw [closedNeighborSetOfSet_singleton, closedNeighborSet_eq_insert, hN0, hN1]
    decide
  have hNS03_open : neighborSetOfSet unconfinedWitnessHypergraph {3, 0} = {1, 2, 4} := by
    ext u
    rw [mem_neighborSetOfSet_iff]
    simp only [adj_iff]
    fin_cases u <;> decide
  have hNS03_closed : closedNeighborSetOfSet unconfinedWitnessHypergraph {3, 0} = Finset.univ := by
    ext u
    simp only [Finset.mem_univ, iff_true, mem_closedNeighborSetOfSet_iff, adj_iff]
    fin_cases u <;> decide
  have hchild2 : IsChild unconfinedWitnessHypergraph (insert 3 {0}) 2 := by
    rw [isChild_iff, hNS03_open, hN2]
    decide
  have hstep2 : neighborSet unconfinedWitnessHypergraph 2 \
      closedNeighborSetOfSet unconfinedWitnessHypergraph (insert 3 {0}) = ∅ := by
    rw [hNS03_closed, hN2]
    decide
  have hunc : IsUnconfined unconfinedWitnessHypergraph 0 :=
    isUnconfined_iff.mpr ⟨Finset.mem_univ 0,
      IsUnconfinedFrom.step hchild1 hstep1 (IsUnconfinedFrom.empty hchild2 hstep2)⟩
  have hnotdom : ∀ v : Fin 5, ¬ Dominates unconfinedWitnessHypergraph 0 v := by
    intro v hdom
    have h0v : v ∈ neighborSet unconfinedWitnessHypergraph 0 :=
      mem_neighborSet_iff.mpr (dominates_iff.mp hdom).1
    rw [hN0] at h0v
    have hv : v = 1 ∨ v = 2 := by simpa using h0v
    rcases hv with rfl | rfl
    · have h3 : (3 : Fin 5) ∈ closedNeighborSet unconfinedWitnessHypergraph 0 :=
        (dominates_iff.mp hdom).2 (by rw [closedNeighborSet_eq_insert, hN1]; decide)
      rw [closedNeighborSet_eq_insert, hN0] at h3
      exact absurd h3 (by decide)
    · have h4 : (4 : Fin 5) ∈ closedNeighborSet unconfinedWitnessHypergraph 0 :=
        (dominates_iff.mp hdom).2 (by rw [closedNeighborSet_eq_insert, hN2]; decide)
      rw [closedNeighborSet_eq_insert, hN0] at h4
      exact absurd h4 (by decide)
  exact ⟨hunc, hnotdom, (reduction_unconfined hunc).2.1⟩

/-- A `4`-vertex, `3`-edge hypergraph exercising Reductions 1, 2, 3, 4, Lemma 1, and multi-step
`ReductionSeq` reduction to the empty hypergraph: `e₀ = {0}`, `e₁ = {0, 1}`, `e₂ = {0, 1, 2}`, and
isolated vertex `3`. -/
def basicRulesWitnessHypergraph : MultiHypergraph (Fin 4) (Fin 3) :=
  mkFinHypergraph fun e ↦ match e with
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {0, 1}
    | ⟨2, _⟩ => {0, 1, 2}

/-- Combined non-vacuity witness exercising Reductions 1–4, Lemma 1 (`lem_unconfined`), and a
multi-step `ReductionSeq` chain (`main.tex:608-651, 760-766, 787-796`). -/
theorem basicRules_and_framework_witness :
    #(basicRulesWitnessHypergraph.inc 0) = 1 ∧
      basicRulesWitnessHypergraph.inc 1 ⊆ basicRulesWitnessHypergraph.inc 2 ∧
      basicRulesWitnessHypergraph.degree 3 = 0 ∧
      basicRulesWitnessHypergraph.degree 2 = 1 ∧
      strongIndepNum basicRulesWitnessHypergraph = 2 ∧
      (∀ I : Finset (Fin 4), IsMaximumStrongIndepSet basicRulesWitnessHypergraph I →
        ({3} : Finset (Fin 4)) ⊆ I) ∧
      ∃ H' F, ReductionSeq basicRulesWitnessHypergraph H' F ∧ #F = 2 ∧
        strongIndepNum H' = 0 := by
  have hcard0 : #(basicRulesWitnessHypergraph.inc 0) = 1 := by decide
  have hsub12 : basicRulesWitnessHypergraph.inc 1 ⊆ basicRulesWitnessHypergraph.inc 2 := by decide
  have hinc3 : basicRulesWitnessHypergraph.incEdges 3 = ∅ := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hd3 : basicRulesWitnessHypergraph.degree 3 = 0 := by
    rw [MultiHypergraph.degree_def, hinc3]; decide
  have hinc2 : basicRulesWitnessHypergraph.incEdges 2 = {2} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    fin_cases e <;> decide
  have hd2 : basicRulesWitnessHypergraph.degree 2 = 1 := by
    rw [MultiHypergraph.degree_def, hinc2]; decide
  have hstep1 : ReductionStep basicRulesWitnessHypergraph
      (deleteVert basicRulesWitnessHypergraph 3) {3} :=
    ReductionStep.degreeZero (Finset.mem_univ 3) hd3
  set H₁ := deleteVert basicRulesWitnessHypergraph 3
  have h2_H1 : (2 : Fin 4) ∈ H₁.verts :=
    mem_deleteVert_verts_iff.mpr ⟨Finset.mem_univ 2, by decide⟩
  have hinc2_H1 : H₁.incEdges 2 = {2} := by
    ext e
    rw [MultiHypergraph.mem_incEdges_iff]
    simp only [H₁, mem_deleteVert_edges_iff, mem_deleteVert_inc_iff]
    fin_cases e <;> decide
  have hd2_H1 : H₁.degree 2 = 1 := by
    rw [MultiHypergraph.degree_def, hinc2_H1]; decide
  have hstep2 : ReductionStep H₁ (deleteVerts H₁ (closedNeighborSet H₁ 2)) {2} :=
    ReductionStep.degreeOne h2_H1 hd2_H1
  set H₂ := deleteVerts H₁ (closedNeighborSet H₁ 2)
  have hseq : ReductionSeq basicRulesWitnessHypergraph H₂ ({2} ∪ {3}) :=
    ReductionSeq.step hstep1 (ReductionSeq.step hstep2 (ReductionSeq.refl H₂))
  have hN2_H1 : closedNeighborSet H₁ 2 = {0, 1, 2} := by
    ext u
    rw [mem_closedNeighborSet_iff, adj_iff]
    simp only [H₁, mem_deleteVert_edges_iff, mem_deleteVert_inc_iff]
    fin_cases u <;> decide
  have hH2_verts : H₂.verts = ∅ := by
    ext u
    simp only [H₂, mem_deleteVerts_verts_iff, hN2_H1, H₁, mem_deleteVert_verts_iff,
      Finset.notMem_empty, iff_false]
    fin_cases u <;> decide
  have hαH2 : strongIndepNum H₂ = 0 := by
    have hle := strongIndepNum_le_card_verts H₂
    rw [hH2_verts, Finset.card_empty] at hle
    omega
  have hsound := hseq.sound
  have hα : strongIndepNum basicRulesWitnessHypergraph = 2 := by
    rw [hsound.2.2.2.1, hαH2]
    decide
  refine ⟨hcard0, hsub12, hd3, hd2, hα, fun I hImis ↦ ?_, H₂, {2} ∪ {3}, hseq, by decide, hαH2⟩
  exact Finset.singleton_subset_iff.mpr (degreeZero_mem_every_mis (Finset.mem_univ 3) hd3 hImis)

end UnconfinedAndFrameworkWitnesses

end Papers.arxiv_2602_10781
