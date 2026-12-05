module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.Cutting
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Optimization.Combinatorial.Greedy
public import TauCeti.Combinatorics.Graph.Union

/-!
# Maximal Acyclic Extensions, Cutting Traces, and Kruskal Spanning-Tree Equivalence

This module formalizes `Proposition \ref{main_proposition}` and the induction and Kruskal
optimality machinery behind `Theorem \ref{main_theorem}` and `Theorem \ref{thm:Kruskal}` of
Bruned–Clarisse (`arXiv:2609.38061`).

## Main declarations

* `compatible_of_disjoint_edgeSet`, `augmentGraph`: adding a subset `K ⊆ M.bonds` disjoint from
  `E(G)` via `Graph.Compatible.union`.
* `main_proposition_step`, `main_proposition_greedy`: `Proposition \ref{main_proposition}` — for any
  forest `G` with `(M.atoms : Set α) ⊆ V(G)` and `Disjoint E(G) (M.bonds : Set β)`, and any cut
  subset `S : Finset α`, one can add a maximum-cardinality (and minimum-weight along any greedy
  order `σ`) subset `K ⊆ M.removedBonds S` such that `augmentGraph G M K` stays acyclic; moreover,
  every inclusion-maximal acyclic extension attains the same maximum cardinality.
* `greedyFinsetOn_split`: factoring `Matroid.greedyFinsetOn` across a prefix/suffix partition via
  matroid contraction `M₀ ／ G₁`.
* `residualMolecule`, `stepRemovedBonds`, `CuttingTrace`, `traceSpanningForest`,
  `traceSpanningTree`, `trace_eq_kruskalGreedy`: induction along any exhaustive sequence of
  cutting steps yields a spanning forest (and a spanning tree when `M.bondGraph.Connected`)
  agreeing identically with `M.bondGraph.cycleMatroid.greedyFinsetOn` and minimizing total weight.

## Source correspondence

* Section 1, `Proposition \ref{main_proposition}` (`main.tex` lines 1323–1331):
  `main_proposition_step`, `main_proposition_greedy`.
* Section 1 & Section 3, `Theorem \ref{main_theorem}` & `Theorem \ref{thm:Kruskal}`
  (`main.tex` lines 1311–1315, 1768–1772): `CuttingTrace`, `traceSpanningForest`,
  `traceSpanningTree`, `trace_eq_kruskalGreedy`, `trace_min_weight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Matroid
open scoped Graph Matroid

section AugmentGraph

variable {α β : Type*}

/-- Graphs with disjoint edge sets are `Graph.Compatible`. -/
theorem compatible_of_disjoint_edgeSet {G H : Graph α β} (hdisj : Disjoint E(G) E(H)) :
    G.Compatible H :=
  fun _ heG heH ↦ False.elim (Set.disjoint_left.mp hdisj heG heH)

/-- Extending a graph `G` by a subset `K` of edges from `M.bondGraph` disjoint from `E(G)`. -/
def augmentGraph (G : Graph α β) (M : Molecule α β) (K : Set β)
    (hdisj : Disjoint E(G) K) : Graph α β :=
  (compatible_of_disjoint_edgeSet (G := G) (H := M.bondGraph.restrict K)
    (hdisj.mono_right (by rw [Graph.edgeSet_restrict]; exact Set.inter_subset_right))).union

theorem vertexSet_augmentGraph_eq {G : Graph α β} {M : Molecule α β} {K : Set β}
    (hdisj : Disjoint E(G) K) :
    V(augmentGraph G M K hdisj) = V(G) ∪ V(M.bondGraph) := by
  rw [augmentGraph, Graph.Compatible.vertexSet_union, Graph.vertexSet_restrict]

@[simp]
theorem vertexSet_augmentGraph {G : Graph α β} {M : Molecule α β} {K : Set β}
    (hdisj : Disjoint E(G) K) (hV : (M.atoms : Set α) ⊆ V(G)) :
    V(augmentGraph G M K hdisj) = V(G) := by
  rw [vertexSet_augmentGraph_eq, Molecule.vertexSet_bondGraph]
  exact Set.union_eq_left.mpr hV

@[simp]
theorem edgeSet_augmentGraph {G : Graph α β} {M : Molecule α β} {K : Set β}
    (hdisj : Disjoint E(G) K) (hKB : K ⊆ (M.bonds : Set β)) :
    E(augmentGraph G M K hdisj) = E(G) ∪ K := by
  rw [augmentGraph, Graph.Compatible.edgeSet_union, Graph.edgeSet_restrict,
    Molecule.edgeSet_bondGraph, Set.inter_eq_right.mpr hKB]

theorem augmentGraph_isLink_iff {G : Graph α β} {M : Molecule α β} {K : Set β}
    (hdisj : Disjoint E(G) K) {e : β} {x y : α} :
    (augmentGraph G M K hdisj).IsLink e x y ↔
      G.IsLink e x y ∨ (e ∈ K ∧ M.bondGraph.IsLink e x y) := by
  rw [augmentGraph, Graph.Compatible.union_isLink, Graph.restrict_isLink]

theorem augmentGraph_restrict_left {G : Graph α β} {M : Molecule α β} {R : Set β}
    (hdisj : Disjoint E(G) R) (hV : (M.atoms : Set α) ⊆ V(G)) :
    (augmentGraph G M R hdisj).restrict E(G) = G := by
  refine Graph.ext (by rw [Graph.vertexSet_restrict, vertexSet_augmentGraph hdisj hV]) ?_
  intro e x y
  rw [Graph.restrict_isLink, augmentGraph_isLink_iff]
  constructor
  · rintro ⟨he, hG | ⟨heR, _⟩⟩
    · exact hG
    · exact False.elim (Set.disjoint_left.mp hdisj he heR)
  · intro hG
    exact ⟨hG.edge_mem, Or.inl hG⟩

theorem augmentGraph_subset_restrict {G : Graph α β} {M : Molecule α β} {R K : Set β}
    (hdisj : Disjoint E(G) R) (hKR : K ⊆ R) (hV : (M.atoms : Set α) ⊆ V(G)) :
    augmentGraph G M K (hdisj.mono_right hKR) =
      (augmentGraph G M R hdisj).restrict (E(G) ∪ K) := by
  refine Graph.ext ?_ ?_
  · rw [Graph.vertexSet_restrict, vertexSet_augmentGraph _ hV, vertexSet_augmentGraph _ hV]
  · intro e x y
    rw [Graph.restrict_isLink, augmentGraph_isLink_iff, augmentGraph_isLink_iff]
    constructor
    · rintro (hG | ⟨heK, hM⟩)
      · exact ⟨Or.inl hG.edge_mem, Or.inl hG⟩
      · exact ⟨Or.inr heK, Or.inr ⟨hKR heK, hM⟩⟩
    · rintro ⟨heG | heK, hG | ⟨heR, hM⟩⟩
      · exact Or.inl hG
      · exact False.elim (Set.disjoint_left.mp hdisj heG heR)
      · exact False.elim (Set.disjoint_left.mp hdisj hG.edge_mem (hKR heK))
      · exact Or.inr ⟨heK, hM⟩

theorem augmentGraph_isForest_iff_indep {G : Graph α β} {M : Molecule α β} {R K : Set β}
    (hdisj : Disjoint E(G) R) (hKR : K ⊆ R) (hRB : R ⊆ (M.bonds : Set β))
    (hV : (M.atoms : Set α) ⊆ V(G)) :
    (augmentGraph G M K (hdisj.mono_right hKR)).IsForest ↔
      (augmentGraph G M R hdisj).cycleMatroid.Indep (E(G) ∪ K) := by
  rw [Graph.cycleMatroid_indep_iff, edgeSet_augmentGraph hdisj hRB,
    ← augmentGraph_subset_restrict hdisj hKR hV]
  refine ⟨fun hF ↦ ⟨Set.union_subset Set.subset_union_left
    (hKR.trans Set.subset_union_right), hF⟩, fun h ↦ h.2⟩

/-- Every spanning subgraph `G ≤s H` equals `H.restrict E(G)`. -/
theorem eq_restrict_of_isSpanningSubgraph {G H : Graph α β} (h : G ≤s H) :
    G = H.restrict E(G) := by
  refine Graph.ext (by rw [Graph.vertexSet_restrict, h.vertexSet_eq]) fun e x y ↦ ?_
  rw [Graph.restrict_isLink]
  constructor
  · intro hG
    exact ⟨hG.edge_mem, h.le.isLink_mono hG⟩
  · rintro ⟨heG, hH⟩
    obtain ⟨x', y', hG'⟩ := Graph.exists_isLink_of_mem_edgeSet heG
    have hH' := h.le.isLink_mono hG'
    rcases hH.eq_and_eq_or_eq_and_eq hH' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG'
    · exact hG'.symm

theorem augmentGraph_eq_restrict {M₀ M : Molecule α β} {G : Graph α β} {K : Set β}
    (hGspan : G ≤s M₀.bondGraph) (hMle : M.bondGraph ≤ M₀.bondGraph)
    (hKB : K ⊆ (M.bonds : Set β)) (hdisj : Disjoint E(G) K) :
    augmentGraph G M K hdisj = M₀.bondGraph.restrict (E(G) ∪ K) := by
  have hMV : (M.atoms : Set α) ⊆ V(G) := by
    rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
    exact hMle.vertexSet_mono
  refine Graph.ext (by rw [vertexSet_augmentGraph hdisj hMV, Graph.vertexSet_restrict,
    hGspan.vertexSet_eq]) fun e x y ↦ ?_
  rw [Graph.restrict_isLink, augmentGraph_isLink_iff]
  constructor
  · rintro (hG | ⟨heK, hM⟩)
    · exact ⟨Or.inl hG.edge_mem, hGspan.le.isLink_mono hG⟩
    · exact ⟨Or.inr heK, hMle.isLink_mono hM⟩
  · rintro ⟨heG | heK, hM₀⟩
    · left
      rw [eq_restrict_of_isSpanningSubgraph hGspan, Graph.restrict_isLink]
      exact ⟨heG, hM₀⟩
    · right
      refine ⟨heK, ?_⟩
      have heM : e ∈ E(M.bondGraph) := by
        rw [Molecule.edgeSet_bondGraph]
        exact hKB heK
      obtain ⟨x', y', hM'⟩ := Graph.exists_isLink_of_mem_edgeSet heM
      have hM₀' := hMle.isLink_mono hM'
      rcases hM₀.eq_and_eq_or_eq_and_eq hM₀' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hM'
      · exact hM'.symm

end AugmentGraph

/-! ### `Proposition \ref{main_proposition}`: Maximal acyclic step extension -/

section MainProposition

variable {α β : Type*}

/-- Matroid of candidate edges `R ⊆ M.bonds` obtained by contracting `E(G)` in the ambient union
graph `G ∪ (M.bondGraph ↾ R)`. -/
noncomputable def stepExtensionMatroid (G : Graph α β) (M : Molecule α β) (R : Finset β)
    (hdisj : Disjoint E(G) (R : Set β)) : Matroid β :=
  ((augmentGraph G M (R : Set β) hdisj).cycleMatroid ／ E(G)) ↾ (R : Set β)

theorem stepExtensionMatroid_ground {G : Graph α β} {M : Molecule α β} {R : Finset β}
    (hdisj : Disjoint E(G) (R : Set β)) :
    (stepExtensionMatroid G M R hdisj).E = (R : Set β) := by
  rw [stepExtensionMatroid, Matroid.restrict_ground_eq]

theorem stepExtensionMatroid_indep_iff {G : Graph α β} {M : Molecule α β} {R : Finset β}
    (hG : G.IsForest) (hV : (M.atoms : Set α) ⊆ V(G))
    (hdisj : Disjoint E(G) (R : Set β)) (hRB : R ⊆ M.bonds) {K : Finset β} :
    (stepExtensionMatroid G M R hdisj).Indep (K : Set β) ↔
      K ⊆ R ∧ ∃ hK : Disjoint E(G) (K : Set β),
        (augmentGraph G M (K : Set β) hK).IsForest := by
  have hEG_indep : (augmentGraph G M (R : Set β) hdisj).cycleMatroid.Indep E(G) := by
    rw [Graph.cycleMatroid_indep_iff, edgeSet_augmentGraph hdisj (Finset.coe_subset.mpr hRB),
      augmentGraph_restrict_left hdisj hV]
    exact ⟨Set.subset_union_left, hG⟩
  rw [stepExtensionMatroid, Matroid.restrict_indep_iff, hEG_indep.contract_indep_iff]
  constructor
  · rintro ⟨⟨hKdisj, hK_ind⟩, hKR⟩
    have hKR' : K ⊆ R := Finset.coe_subset.mp hKR
    have hKdisj' : Disjoint E(G) (K : Set β) := hdisj.mono_right hKR'
    refine ⟨hKR', hKdisj', ?_⟩
    rw [augmentGraph_isForest_iff_indep hdisj hKR' (Finset.coe_subset.mpr hRB) hV, Set.union_comm]
    exact hK_ind
  · rintro ⟨hKR', hKdisj', hKF⟩
    have hKR : (K : Set β) ⊆ (R : Set β) := Finset.coe_subset.mpr hKR'
    refine ⟨⟨hKdisj'.symm, ?_⟩, hKR⟩
    rw [Set.union_comm, ← augmentGraph_isForest_iff_indep hdisj hKR
      (Finset.coe_subset.mpr hRB) hV]
    exact hKF

/-- **Weighted `Proposition \ref{main_proposition}`**: given a forest `G` with `M.atoms ⊆ V(G)`
and `Disjoint E(G) (M.bonds : Set β)`, a cut subset `S`, and any edge ordering
`σ : Fin (M.removedBonds S).card ≃ ↥(M.removedBonds S)`, greedy selection yields
`K ⊆ M.removedBonds S` such that `augmentGraph G M K` is a forest, `K` is inclusion-maximal and
maximum-cardinality among all acyclic extensions in `M.removedBonds S`, and `K` minimizes
`∑ e ∈ K, c e` over all inclusion-maximal acyclic extensions whenever `c ∘ σ` is monotone. -/
theorem main_proposition_greedy [DecidableEq α] [DecidableEq β]
    {G : Graph α β} {M : Molecule α β}
    (hG : G.IsForest) (hV : (M.atoms : Set α) ⊆ V(G))
    (hdisj : Disjoint E(G) (M.bonds : Set β)) (S : Finset α)
    (σ : Fin (M.removedBonds S).card ≃ ↥(M.removedBonds S)) :
    let R := M.removedBonds S
    let hdisjR : Disjoint E(G) (R : Set β) :=
      hdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
    let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R σ
    K ⊆ R ∧
    (∃ hK : Disjoint E(G) (K : Set β), (augmentGraph G M (K : Set β) hK).IsForest) ∧
    (∀ K' ⊆ R, ∀ hK' : Disjoint E(G) (K' : Set β),
      (augmentGraph G M (K' : Set β) hK').IsForest → K'.card ≤ K.card) ∧
    (∀ e ∈ R \ K, ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
      ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest) ∧
    (∀ (c : β → ℝ), Monotone (fun i ↦ c (σ i)) →
      ∀ B ⊆ R, ∀ hB : Disjoint E(G) (B : Set β),
        (augmentGraph G M (B : Set β) hB).IsForest →
        (∀ e ∈ R \ B, ∀ hBins : Disjoint E(G) ((insert e B : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e B : Finset β) : Set β) hBins).IsForest) →
        ∑ e ∈ K, c e ≤ ∑ e ∈ B, c e) := by
  intro R hdisjR K
  let N := stepExtensionMatroid G M R hdisjR
  have hRB : R ⊆ M.bonds := M.removedBonds_subset_bonds S
  have hNE : N.E ⊆ (R : Set β) := by rw [stepExtensionMatroid_ground hdisjR]
  have hBaseK : N.IsBase (K : Set β) := Matroid.isBase_greedyFinsetOn hNE σ
  have hKR : K ⊆ R := N.greedyFinsetOn_subset R σ
  have hKF : ∃ hK : Disjoint E(G) (K : Set β), (augmentGraph G M (K : Set β) hK).IsForest :=
    ((stepExtensionMatroid_indep_iff hG hV hdisjR hRB).mp hBaseK.indep).2
  refine ⟨hKR, hKF, fun K' hK'R hK'disj hK'F ↦ ?_, fun e he hKins hFins ↦ ?_,
      fun c hcσ B hBR hBdisj hBF hBmax ↦ ?_⟩
  · have hK'ind : N.Indep (K' : Set β) :=
      (stepExtensionMatroid_indep_iff hG hV hdisjR hRB).mpr ⟨hK'R, hK'disj, hK'F⟩
    obtain ⟨B', hB'base, hK'B'⟩ := hK'ind.exists_isBase_superset
    have hB'fin : (B' : Set β).Finite :=
      (Set.toFinite (R : Set β)).subset (hB'base.subset_ground.trans hNE)
    have hle1 : (K' : Set β).ncard ≤ B'.ncard := Set.ncard_le_ncard hK'B' hB'fin
    rw [Set.ncard_coe_finset] at hle1
    have hcard_eq : B'.ncard = (K : Set β).ncard :=
      hB'base.ncard_eq_rank.trans hBaseK.ncard_eq_rank.symm
    rw [hcard_eq, Set.ncard_coe_finset] at hle1
    exact hle1
  · rw [Finset.mem_sdiff] at he
    have hinsInd : N.Indep ((insert e K : Finset β) : Set β) :=
      (stepExtensionMatroid_indep_iff hG hV hdisjR hRB).mpr
        ⟨Finset.insert_subset he.1 hKR, hKins, hFins⟩
    have hsub : (K : Set β) ⊆ ((insert e K : Finset β) : Set β) :=
      Finset.coe_subset.mpr (Finset.subset_insert e K)
    have heq := hBaseK.eq_of_subset_indep hinsInd hsub
    have hmem : e ∈ (K : Set β) := by rw [heq]; exact Finset.mem_insert_self e K
    exact he.2 hmem
  · have hBaseB : N.IsBase (B : Set β) := by
      refine N.isBase_iff_maximal_indep.mpr ⟨
        (stepExtensionMatroid_indep_iff hG hV hdisjR hRB).mpr ⟨hBR, hBdisj, hBF⟩,
        fun J hJ hBJ e heJ ↦ ?_⟩
      by_contra heB
      have heR : e ∈ R := Finset.mem_coe.mp (hNE (hJ.subset_ground heJ))
      have hinsB : (insert e B : Finset β) ⊆ R := Finset.insert_subset heR hBR
      have hdisjIns : Disjoint E(G) ((insert e B : Finset β) : Set β) :=
        hdisjR.mono_right (Finset.coe_subset.mpr hinsB)
      have hsubJ : ((insert e B : Finset β) : Set β) ⊆ J := by
        intro x hx
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx
        · exact heJ
        · exact hBJ hx
      have hinsInd : N.Indep ((insert e B : Finset β) : Set β) := hJ.subset hsubJ
      have hinsF := ((stepExtensionMatroid_indep_iff hG hV hdisjR hRB).mp hinsInd).2
      obtain ⟨_, hF⟩ := hinsF
      exact hBmax e (Finset.mem_sdiff.mpr ⟨heR, heB⟩) hdisjIns hF
    exact N.sum_greedyFinsetOn_le_sum_of_isBase hNE hcσ hBaseB

end MainProposition

section MainPropositionStep

variable {α β : Type*} [DecidableEq α]

/-- **`Proposition \ref{main_proposition}` (existence form)**: for any cutting step `S` on `M`
and any forest `G` with `M.atoms ⊆ V(G)` and `Disjoint E(G) (M.bonds : Set β)`, there exists a
subset `K ⊆ M.removedBonds S` of maximum cardinality such that adding `K` to `G` keeps the graph
acyclic (`IsForest`). -/
theorem main_proposition_step {G : Graph α β} {M : Molecule α β}
    (hG : G.IsForest) (hV : (M.atoms : Set α) ⊆ V(G))
    (hdisj : Disjoint E(G) (M.bonds : Set β)) (S : Finset α) :
    ∃ K ⊆ M.removedBonds S, ∃ hK : Disjoint E(G) (K : Set β),
      (augmentGraph G M (K : Set β) hK).IsForest ∧
      (∀ K' ⊆ M.removedBonds S, ∀ hK' : Disjoint E(G) (K' : Set β),
        (augmentGraph G M (K' : Set β) hK').IsForest → K'.card ≤ K.card) := by
  classical
  have hcard : (M.removedBonds S).card = Fintype.card ↥(M.removedBonds S) :=
    (Fintype.card_coe (M.removedBonds S)).symm
  let σ : Fin (M.removedBonds S).card ≃ ↥(M.removedBonds S) :=
    (finCongr hcard).trans (Fintype.equivFin ↥(M.removedBonds S)).symm
  obtain ⟨hKR, ⟨hKdisj, hKF⟩, hmax, -⟩ := main_proposition_greedy hG hV hdisj S σ
  exact ⟨_, hKR, hKdisj, hKF, hmax⟩

end MainPropositionStep

/-! ### Splitting `Matroid.greedyFinsetOn` across a cutting partition -/

section GreedySplit

variable {β : Type*} [DecidableEq β]

private lemma greedyChain_eq_union_contract {M₀ : Matroid β} {U U₁ U₂ : Finset β}
    (hdisj : Disjoint U₁ U₂)
    {n₁ n₂ : ℕ} (σ : Fin (n₁ + n₂) ≃ ↥U)
    (σ₁ : Fin n₁ ≃ ↥U₁) (σ₂ : Fin n₂ ≃ ↥U₂)
    (hσ₁ : ∀ i : Fin n₁, (σ (Fin.castAdd n₂ i) : β) = (σ₁ i : β))
    (hσ₂ : ∀ j : Fin n₂, (σ (Fin.natAdd n₁ j) : β) = (σ₂ j : β)) :
    ∀ k : ℕ, (hk : k ≤ n₂) →
      let G₁ := M₀.greedyFinsetOn U₁ σ₁
      let gU := (greedyChain {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)}
        σ ⟨n₁ + k, Nat.lt_succ_of_le (Nat.add_le_add_left hk n₁)⟩).map (.subtype _)
      let g₂ := (greedyChain {S : Finset ↥U₂ |
        ((M₀ ／ (G₁ : Set β)).restrictSubtype (U₂ : Set β)).Indep (S : Set ↥U₂)}
        σ₂ ⟨k, Nat.lt_succ_of_le hk⟩).map (.subtype _)
      gU = G₁ ∪ g₂ := by
  have hpref1 : ∀ j : ℕ, (hj : j ≤ n₁) →
      (greedyChain {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)}
        σ ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right n₁ n₂))⟩).map (.subtype _) =
      (greedyChain {S : Finset ↥U₁ | (M₀.restrictSubtype (U₁ : Set β)).Indep (S : Set ↥U₁)}
        σ₁ ⟨j, Nat.lt_succ_of_le hj⟩).map (.subtype _) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ n₁ := Nat.le_of_succ_le hj
      have ih' := ih hj'
      let jU : Fin (n₁ + n₂) := Fin.castAdd n₂ ⟨j, hj⟩
      let j₁ : Fin n₁ := ⟨j, hj⟩
      have hsuccU : (⟨j + 1, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right n₁ n₂))⟩ :
          Fin (n₁ + n₂ + 1)) = jU.succ := Fin.ext rfl
      have hcastU : (⟨j, Nat.lt_succ_of_le (hj'.trans (Nat.le_add_right n₁ n₂))⟩ :
          Fin (n₁ + n₂ + 1)) = jU.castSucc := Fin.ext rfl
      have hsucc1 : (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (n₁ + 1)) = j₁.succ := Fin.ext rfl
      have hcast1 : (⟨j, Nat.lt_succ_of_le hj'⟩ : Fin (n₁ + 1)) = j₁.castSucc := Fin.ext rfl
      let cU := greedyChain {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)}
        σ jU.castSucc
      let c₁ := greedyChain
        {S : Finset ↥U₁ | (M₀.restrictSubtype (U₁ : Set β)).Indep (S : Set ↥U₁)}
        σ₁ j₁.castSucc
      have hcEq : cU.map (.subtype _) = c₁.map (.subtype _) := by
        simpa only [cU, c₁, hcastU, hcast1] using ih'
      have hcond : insert (σ jU) cU ∈
          {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)} ↔
          insert (σ₁ j₁) c₁ ∈
          {S : Finset ↥U₁ | (M₀.restrictSubtype (U₁ : Set β)).Indep (S : Set ↥U₁)} := by
        simp only [Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff]
        have hval : (σ jU : β) = (σ₁ j₁ : β) := hσ₁ j₁
        have hL : Subtype.val '' ((insert (σ jU) cU : Finset ↥U) : Set ↥U) =
            insert (σ₁ j₁ : β) ((c₁.map (.subtype _) : Finset β) : Set β) := by
          rw [Finset.coe_insert, Set.image_insert_eq, hval,
            ← Function.Embedding.coe_subtype (p := (· ∈ U)), ← Finset.coe_map, hcEq]
        have hR : Subtype.val '' ((insert (σ₁ j₁) c₁ : Finset ↥U₁) : Set ↥U₁) =
            insert (σ₁ j₁ : β) ((c₁.map (.subtype _) : Finset β) : Set β) := by
          rw [Finset.coe_insert, Set.image_insert_eq,
            ← Function.Embedding.coe_subtype (p := (· ∈ U₁)), ← Finset.coe_map]
        erw [hL, hR]
      rw [hsuccU, hsucc1]
      classical
      by_cases h1 : insert (σ₁ j₁) c₁ ∈
          {S : Finset ↥U₁ | (M₀.restrictSubtype (U₁ : Set β)).Indep (S : Set ↥U₁)}
      · have hU' := hcond.mpr h1
        rw [greedyChain_succ_of_mem hU', greedyChain_succ_of_mem h1, Finset.map_insert,
          Finset.map_insert, Function.Embedding.coe_subtype, Function.Embedding.coe_subtype,
          hσ₁ j₁, hcEq]
      · have hU' := mt hcond.mp h1
        rw [greedyChain_succ_of_notMem hU', greedyChain_succ_of_notMem h1]
        exact hcEq
  intro k hk
  induction k with
  | zero =>
    have h0 := hpref1 n₁ le_rfl
    have hG₁ : M₀.greedyFinsetOn U₁ σ₁ =
        (greedyChain {S : Finset ↥U₁ | (M₀.restrictSubtype (U₁ : Set β)).Indep (S : Set ↥U₁)}
          σ₁ ⟨n₁, Nat.lt_succ_self n₁⟩).map (.subtype _) := rfl
    simpa [hG₁] using h0
  | succ k ih =>
    have hk' : k ≤ n₂ := Nat.le_of_succ_le hk
    have ih' := ih hk'
    let jU : Fin (n₁ + n₂) := Fin.natAdd n₁ ⟨k, hk⟩
    let j₂ : Fin n₂ := ⟨k, hk⟩
    have hsuccU : (⟨n₁ + (k + 1), Nat.lt_succ_of_le (Nat.add_le_add_left hk n₁)⟩ :
        Fin (n₁ + n₂ + 1)) = jU.succ := by apply Fin.ext; simp [jU]; omega
    have hcastU : (⟨n₁ + k, Nat.lt_succ_of_le (Nat.add_le_add_left hk' n₁)⟩ :
        Fin (n₁ + n₂ + 1)) = jU.castSucc := by apply Fin.ext; simp [jU]
    have hsucc2 : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n₂ + 1)) = j₂.succ := Fin.ext rfl
    have hcast2 : (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (n₂ + 1)) = j₂.castSucc := Fin.ext rfl
    set G₁ := M₀.greedyFinsetOn U₁ σ₁
    set cU := greedyChain {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)}
      σ jU.castSucc
    set c₂ := greedyChain {S : Finset ↥U₂ |
      ((M₀ ／ (G₁ : Set β)).restrictSubtype (U₂ : Set β)).Indep (S : Set ↥U₂)}
      σ₂ j₂.castSucc
    have hcEq : cU.map (.subtype _) = G₁ ∪ c₂.map (.subtype _) := by
      simpa only [cU, c₂, hcastU, hcast2] using ih'
    have hG₁_indep : M₀.Indep (G₁ : Set β) := M₀.indep_greedyFinsetOn U₁ σ₁
    have hdisj_ins : Disjoint (Subtype.val '' ((insert (σ₂ j₂) c₂ : Finset ↥U₂) : Set ↥U₂))
        (G₁ : Set β) := by
      rw [Set.disjoint_left]
      rintro x ⟨y, _, rfl⟩ hyG₁
      exact Finset.disjoint_left.mp hdisj (M₀.greedyFinsetOn_subset U₁ σ₁ hyG₁) y.2
    have hcond : insert (σ jU) cU ∈
        {S : Finset ↥U | (M₀.restrictSubtype (U : Set β)).Indep (S : Set ↥U)} ↔
        insert (σ₂ j₂) c₂ ∈ {S : Finset ↥U₂ |
          ((M₀ ／ (G₁ : Set β)).restrictSubtype (U₂ : Set β)).Indep (S : Set ↥U₂)} := by
      simp only [Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff,
        hG₁_indep.contract_indep_iff]
      have hLHS : Subtype.val '' ((insert (σ jU) cU : Finset ↥U) : Set ↥U) =
          (Subtype.val '' ((insert (σ₂ j₂) c₂ : Finset ↥U₂) : Set ↥U₂)) ∪ (G₁ : Set β) := by
        rw [Finset.coe_insert, Set.image_insert_eq, hσ₂ j₂,
          ← Function.Embedding.coe_subtype (p := (· ∈ U)), ← Finset.coe_map, hcEq,
          Finset.coe_union, Finset.coe_insert, Set.image_insert_eq,
          ← Function.Embedding.coe_subtype (p := (· ∈ U₂)), ← Finset.coe_map]
        ext x
        simp [Set.mem_insert_iff, Set.mem_union]
        tauto
      erw [hLHS]
      exact ⟨fun h ↦ ⟨hdisj_ins, h⟩, fun h ↦ h.2⟩
    dsimp only
    rw [hsuccU, hsucc2]
    classical
    by_cases h2 : insert (σ₂ j₂) c₂ ∈ {S : Finset ↥U₂ |
        ((M₀ ／ (G₁ : Set β)).restrictSubtype (U₂ : Set β)).Indep (S : Set ↥U₂)}
    · have hU' := hcond.mpr h2
      rw [greedyChain_succ_of_mem hU', greedyChain_succ_of_mem h2, Finset.map_insert,
        Finset.map_insert, Function.Embedding.coe_subtype, Function.Embedding.coe_subtype,
        hσ₂ j₂, hcEq, Finset.union_insert]
    · have hU' := mt hcond.mp h2
      rw [greedyChain_succ_of_notMem hU', greedyChain_succ_of_notMem h2]
      exact hcEq

/-- Factoring `Matroid.greedyFinsetOn` across a disjoint prefix/suffix split `U = U₁ ∪ U₂`:
greedy selection on `U` equals `G₁ ∪ G₂`, where `G₁` is greedy on `U₁` and `G₂` is greedy on
`U₂` in the contracted matroid `M₀ ／ G₁`. -/
theorem greedyFinsetOn_split (M₀ : Matroid β) {U U₁ U₂ : Finset β}
    (hdisj : Disjoint U₁ U₂)
    {n₁ n₂ : ℕ} (σ : Fin (n₁ + n₂) ≃ ↥U)
    (σ₁ : Fin n₁ ≃ ↥U₁) (σ₂ : Fin n₂ ≃ ↥U₂)
    (hσ₁ : ∀ i : Fin n₁, (σ (Fin.castAdd n₂ i) : β) = (σ₁ i : β))
    (hσ₂ : ∀ j : Fin n₂, (σ (Fin.natAdd n₁ j) : β) = (σ₂ j : β)) :
    let G₁ := M₀.greedyFinsetOn U₁ σ₁
    M₀.greedyFinsetOn U σ = G₁ ∪ (M₀ ／ (G₁ : Set β)).greedyFinsetOn U₂ σ₂ := by
  simpa [Matroid.greedyFinsetOn_def, greedyFinset_def, Fin.last] using
    greedyChain_eq_union_contract hdisj σ σ₁ σ₂ hσ₁ hσ₂ n₂ le_rfl

end GreedySplit

/-! ### Cutting traces, spanning forests/trees, and Kruskal equivalence -/

section CuttingTrace

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Residual molecule after sequentially cutting the atom sets `steps : List (Finset α)`. -/
noncomputable def residualMolecule (M : Molecule α β) : List (Finset α) → Molecule α β
  | [] => M
  | S :: rest => residualMolecule (M.cutAtoms S) rest

@[simp]
theorem residualMolecule_nil (M : Molecule α β) : residualMolecule M [] = M := rfl

@[simp]
theorem residualMolecule_cons (M : Molecule α β) (S : Finset α) (rest : List (Finset α)) :
    residualMolecule M (S :: rest) = residualMolecule (M.cutAtoms S) rest := rfl

/-- Sequence of per-step removed bond sets `R_i` produced by cutting `steps`. -/
noncomputable def stepRemovedBonds (M : Molecule α β) : List (Finset α) → List (Finset β)
  | [] => []
  | S :: rest => M.removedBonds S :: stepRemovedBonds (M.cutAtoms S) rest

@[simp]
theorem stepRemovedBonds_nil (M : Molecule α β) : stepRemovedBonds M [] = [] := rfl

@[simp]
theorem stepRemovedBonds_cons (M : Molecule α β) (S : Finset α) (rest : List (Finset α)) :
    stepRemovedBonds M (S :: rest) =
      M.removedBonds S :: stepRemovedBonds (M.cutAtoms S) rest := rfl

theorem residualMolecule_bonds_subset (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).bonds ⊆ M.bonds := by
  induction steps generalizing M with
  | nil => exact Finset.Subset.rfl
  | cons S rest ih =>
    refine (ih (M.cutAtoms S)).trans ?_
    rw [M.cutAtoms_bonds S]
    exact Finset.sdiff_subset

theorem residualMolecule_atoms_empty_bonds (M : Molecule α β)
    (h : (residualMolecule M []).atoms = ∅) : M.bonds = ∅ := by
  ext e
  simp only [Molecule.mem_bonds_iff, Molecule.isBond_def, Finset.notMem_empty, iff_false, not_and]
  intro heM hc _
  obtain ⟨c, hce⟩ := Option.isSome_iff_exists.mp hc
  have hcM := M.edgeChild_mem e heM c hce
  rw [residualMolecule_nil, Finset.eq_empty_iff_forall_notMem] at h
  exact h c hcM

/-- If `residualMolecule M steps` has no remaining atoms, then the bonds of `M` equal the union
of the per-step removed bond sets. -/
theorem bonds_eq_biUnion_stepRemovedBonds (M : Molecule α β) (steps : List (Finset α))
    (hempty : (residualMolecule M steps).atoms = ∅) :
    (residualMolecule M steps).bonds = ∅ ∧
      M.bonds = (stepRemovedBonds M steps).foldr (· ∪ ·) ∅ := by
  induction steps generalizing M with
  | nil =>
    have hb := residualMolecule_atoms_empty_bonds M hempty
    exact ⟨hb, hb⟩
  | cons S rest ih =>
    obtain ⟨hres, hunion⟩ := ih (M.cutAtoms S) hempty
    refine ⟨hres, ?_⟩
    simp only [stepRemovedBonds_cons, List.foldr_cons]
    rw [← hunion, Finset.union_comm, M.cutAtoms_bonds_union_removedBonds S]

theorem foldr_union_stepRemovedBonds_subset (M : Molecule α β) (steps : List (Finset α)) :
    (stepRemovedBonds M steps).foldr (· ∪ ·) ∅ ⊆ M.bonds := by
  induction steps generalizing M with
  | nil => exact Finset.empty_subset _
  | cons S rest ih =>
    simp only [stepRemovedBonds_cons, List.foldr_cons]
    refine Finset.union_subset (M.removedBonds_subset_bonds S) ?_
    exact (ih (M.cutAtoms S)).trans (by rw [M.cutAtoms_bonds S]; exact Finset.sdiff_subset)

theorem foldr_union_stepRemovedBonds_disjoint_removedBonds (M : Molecule α β)
    (S : Finset α) (rest : List (Finset α)) :
    Disjoint (M.removedBonds S) ((stepRemovedBonds (M.cutAtoms S) rest).foldr (· ∪ ·) ∅) := by
  refine Finset.disjoint_of_subset_right
    (foldr_union_stepRemovedBonds_subset (M.cutAtoms S) rest) ?_
  exact (M.cutAtoms_disjoint_bonds_removedBonds S).symm

/-- Cutting atoms produces a subgraph of the original bond multigraph. -/
theorem cutAtoms_bondGraph_le (M : Molecule α β) (S : Finset α) :
    (M.cutAtoms S).bondGraph ≤ M.bondGraph where
  vertexSet_mono a ha := by
    rw [Molecule.vertexSet_bondGraph, Molecule.cutAtoms_atoms] at ha
    exact (Finset.mem_sdiff.mp ha).1
  isLink_mono e x y h := by
    rw [Molecule.bondGraph_isLink_iff] at h ⊢
    have heM : e ∈ M.edges := by
      rcases h.2 with ⟨hc, _⟩ | ⟨hc, _⟩
      · have hca := (M.cutAtoms_edgeChild_eq_some_iff S e x).mp hc
        have hmem_inc : e ∈ (M.cutAtoms S).incidentEdges x :=
          Molecule.mem_incidentEdges_iff.mpr ⟨h.1, Or.inl hc⟩
        rw [M.cutAtoms_incidentEdges (by simpa [Molecule.cutAtoms_atoms] using hca.2),
          Molecule.mem_incidentEdges_iff] at hmem_inc
        exact hmem_inc.1
      · have hca := (M.cutAtoms_edgeChild_eq_some_iff S e y).mp hc
        have hmem_inc : e ∈ (M.cutAtoms S).incidentEdges y :=
          Molecule.mem_incidentEdges_iff.mpr ⟨h.1, Or.inl hc⟩
        rw [M.cutAtoms_incidentEdges (by simpa [Molecule.cutAtoms_atoms] using hca.2),
          Molecule.mem_incidentEdges_iff] at hmem_inc
        exact hmem_inc.1
    refine ⟨heM, ?_⟩
    rcases h.2 with ⟨hc, hp⟩ | ⟨hc, hp⟩
    · exact Or.inl ⟨((M.cutAtoms_edgeChild_eq_some_iff S e x).mp hc).1,
        ((M.cutAtoms_edgeParent_eq_some_iff S e y).mp hp).1⟩
    · exact Or.inr ⟨((M.cutAtoms_edgeChild_eq_some_iff S e y).mp hc).1,
        ((M.cutAtoms_edgeParent_eq_some_iff S e x).mp hp).1⟩

/-- Inductive maximal-extension cutting execution along `steps : List (Finset α)`: each step `S`
cuts `S` from the current molecule `M_cur` and adds a maximal acyclic subset
`K ⊆ M_cur.removedBonds S` to the maintained forest `G_cur`. -/
inductive CuttingTrace :
    Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | nil (M : Molecule α β) (G : Graph α β) : CuttingTrace M G [] G
  | cons (M : Molecule α β) (G : Graph α β) (S : Finset α) (rest : List (Finset α))
      (K : Finset β) (hKsub : K ⊆ M.removedBonds S)
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds S \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (G_final : Graph α β)
      (htail : CuttingTrace (M.cutAtoms S) (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      CuttingTrace M G (S :: rest) G_final

private lemma cuttingTrace_step_invariants {M₀ M : Molecule α β} {G : Graph α β}
    {S : Finset α} {K : Finset β}
    (hKsub : K ⊆ M.removedBonds S) (hKdisj : Disjoint E(G) (K : Set β))
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hdisjM : Disjoint E(G) (M.bonds : Set β)) :
    (K : Set β) ⊆ (M.bonds : Set β) ∧
    (augmentGraph G M (K : Set β) hKdisj = M₀.bondGraph.restrict (E(G) ∪ (K : Set β))) ∧
    (augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph) ∧
    ((M.cutAtoms S).bondGraph ≤ M₀.bondGraph) ∧
    ((M.atoms : Set α) ⊆ V(G)) ∧
    Disjoint E(augmentGraph G M (K : Set β) hKdisj) ((M.cutAtoms S).bonds : Set β) := by
  have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
    Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds S))
  have hG'eq : augmentGraph G M (K : Set β) hKdisj =
      M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) :=
    augmentGraph_eq_restrict hGspan hMle hKB hKdisj
  have hG'span : augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph := by
    rw [hG'eq]; exact M₀.bondGraph.restrict_isSpanningSubgraph _
  have hM'le : (M.cutAtoms S).bondGraph ≤ M₀.bondGraph :=
    (cutAtoms_bondGraph_le M S).trans hMle
  have hMV : (M.atoms : Set α) ⊆ V(G) := by
    rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
    exact hMle.vertexSet_mono
  have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj) ((M.cutAtoms S).bonds : Set β) := by
    rw [edgeSet_augmentGraph hKdisj hKB]
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdisjM.mono_right (Finset.coe_subset.mpr (by
        rw [M.cutAtoms_bonds S]; exact Finset.sdiff_subset))
    · rw [Set.disjoint_right]
      intro e heC heK
      have heR : e ∈ M.removedBonds S := hKsub (Finset.mem_coe.mp heK)
      exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds S) heR
        (Finset.mem_coe.mp heC)
  exact ⟨hKB, hG'eq, hG'span, hM'le, hMV, hdisj'⟩

/-- Cutting-trace reachability invariant: starting from any forest `G ≤s M₀.bondGraph` with
`M.bondGraph ≤ M₀.bondGraph` and `Disjoint E(G) (M.bonds : Set β)`, `G_final` remains a forest
and spanning subgraph of `M₀.bondGraph` extending `E(G)`, and every bond removed along `steps`
joins vertices mutually reachable in `G_final`. -/
theorem CuttingTrace.invariant {M₀ M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : CuttingTrace M G steps G_final)
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hdisjM : Disjoint E(G) (M.bonds : Set β)) :
    G_final.IsForest ∧
    G_final ≤s M₀.bondGraph ∧
    E(G) ⊆ E(G_final) ∧
    ∀ e ∈ M.bonds \ (residualMolecule M steps).bonds, ∀ x y,
      M₀.bondGraph.IsLink e x y → G_final.Reachable x y := by
  revert hMle hGspan hGF hdisjM
  induction ht with
  | nil M G =>
    intro hMle hGspan hGF hdisjM
    refine ⟨hGF, hGspan, Subset.rfl, fun e he _ _ _ ↦ ?_⟩
    rw [residualMolecule_nil, Finset.sdiff_self] at he
    exact False.elim (Finset.notMem_empty e he)
  | cons M G S rest K hKsub hKdisj hKforest hKmax G_final htail ih =>
    intro hMle hGspan hGF hdisjM
    set G' := augmentGraph G M (K : Set β) hKdisj
    obtain ⟨hKB, hG'eq, hG'span, hM'le, _, hdisj'⟩ :=
      cuttingTrace_step_invariants hKsub hKdisj hMle hGspan hdisjM
    change G' = M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) at hG'eq
    change G' ≤s M₀.bondGraph at hG'span
    obtain ⟨hF_fin, hspan_fin, hE_fin, hreach_tail⟩ := ih hM'le hG'span hKforest hdisj'
    have hG'E : E(G') ⊆ E(G_final) := hE_fin
    have hEG' : E(G) ⊆ E(G') := by
      rw [edgeSet_augmentGraph hKdisj hKB]
      exact Set.subset_union_left
    have hG'le_fin : G' ≤ G_final := by
      rw [eq_restrict_of_isSpanningSubgraph hG'span, eq_restrict_of_isSpanningSubgraph hspan_fin]
      exact M₀.bondGraph.restrict_mono_right hG'E
    refine ⟨hF_fin, hspan_fin, hEG'.trans hG'E, fun e he x y hM₀link ↦ ?_⟩
    rw [Finset.mem_sdiff, residualMolecule_cons] at he
    obtain ⟨heM, he_not_res⟩ := he
    rw [← M.cutAtoms_bonds_union_removedBonds S, Finset.mem_union] at heM
    rcases heM with heC | heR
    · exact hreach_tail e (Finset.mem_sdiff.mpr ⟨heC, he_not_res⟩) x y hM₀link
    · by_cases heK : e ∈ K
      · have he_fin : e ∈ E(G_final) := hG'E (by
          rw [edgeSet_augmentGraph hKdisj hKB]
          exact Or.inr (Finset.mem_coe.mpr heK))
        have hlink_fin : G_final.IsLink e x y := by
          rw [eq_restrict_of_isSpanningSubgraph hspan_fin, Graph.restrict_isLink]
          exact ⟨he_fin, hM₀link⟩
        exact hlink_fin.reachable
      · have he_not_EG : e ∉ E(G) := Set.disjoint_right.mp hdisjM
          (Finset.mem_coe.mpr (M.removedBonds_subset_bonds S heR))
        have he_not_EK : e ∉ E(G) ∪ (K : Set β) := by
          rintro (h1 | h2)
          · exact he_not_EG h1
          · exact heK (Finset.mem_coe.mp h2)
        have hKB_ins : ((insert e K : Finset β) : Set β) ⊆ (M.bonds : Set β) :=
          Finset.coe_subset.mpr (Finset.insert_subset
            (M.removedBonds_subset_bonds S heR) (hKsub.trans (M.removedBonds_subset_bonds S)))
        have hdisj_ins : Disjoint E(G) ((insert e K : Finset β) : Set β) :=
          hdisjM.mono_right hKB_ins
        have hnotF_aug :
            ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hdisj_ins).IsForest :=
          hKmax e (Finset.mem_sdiff.mpr ⟨heR, heK⟩) hdisj_ins
        have haug_ins :
            augmentGraph G M ((insert e K : Finset β) : Set β) hdisj_ins =
              M₀.bondGraph.restrict (insert e (E(G) ∪ (K : Set β))) := by
          rw [augmentGraph_eq_restrict hGspan hMle hKB_ins hdisj_ins, Finset.coe_insert,
            Set.union_insert]
        rw [haug_ins] at hnotF_aug
        have hF_res : (M₀.bondGraph.restrict (E(G) ∪ (K : Set β))).IsForest := by
          rw [← hG'eq]; exact hKforest
        have hreach_G' : G'.Reachable x y := by
          rw [hG'eq]
          exact hF_res.reachable_restrict_of_not_isForest_insert hM₀link he_not_EK hnotF_aug
        exact hreach_G'.mono hG'le_fin

omit [DecidableEq α] [DecidableEq β] in
private lemma noEdge_init_invariants (M : Molecule α β) :
    Graph.noEdge (M.atoms : Set α) β ≤s M.bondGraph ∧
    (Graph.noEdge (M.atoms : Set α) β).IsForest ∧
    Disjoint E(Graph.noEdge (M.atoms : Set α) β) (M.bonds : Set β) :=
  ⟨⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩,
    Graph.isForest_noEdge _,
    by rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _⟩

/-- Every exhaustive `CuttingTrace` starting from the edgeless graph on `M.atoms` produces a
spanning forest of `M.bondGraph` and hence a base of `M.bondGraph.cycleMatroid`. -/
theorem CuttingTrace.isSpanningForest {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅) :
    G_final.IsSpanningForest M.bondGraph ∧
    M.bondGraph.cycleMatroid.IsBase E(G_final) := by
  obtain ⟨hG0_span, hG0_F, hG0_disj⟩ := noEdge_init_invariants M
  obtain ⟨hF, hspan, _, hreach⟩ := ht.invariant le_rfl hG0_span hG0_F hG0_disj
  have hres_bonds := (bonds_eq_biUnion_stepRemovedBonds M steps hempty).1
  have hwalk : ∀ {a c : α}, a ∈ V(M.bondGraph) → M.bondGraph.Walk a c →
      G_final.Reachable a c := by
    intro a c ha p
    induction p with
    | nil => exact Graph.Reachable.refl (hspan.vertexSet_eq.symm ▸ ha)
    | @cons a b _ e he _ ih =>
      have heM : e ∈ M.bonds := Finset.mem_coe.mp (M.edgeSet_bondGraph ▸ he.edge_mem)
      have he_diff : e ∈ M.bonds \ (residualMolecule M steps).bonds := by
        rw [hres_bonds, Finset.sdiff_empty]; exact heM
      exact (hreach e he_diff a b he).trans (ih he.right_mem)
  have hsf : G_final.IsSpanningForest M.bondGraph := by
    rw [Graph.isSpanningForest_def]
    refine ⟨hspan, hF, fun x y ↦ ⟨Graph.Reachable.mono hspan.le, fun hr ↦ ?_⟩⟩
    obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    exact hwalk hx p
  have hG_eq : M.bondGraph.restrict E(G_final) = G_final :=
    (eq_restrict_of_isSpanningSubgraph hspan).symm
  have hbase : M.bondGraph.cycleMatroid.IsBase E(G_final) := by
    rw [Graph.cycleMatroid_isBase_iff, hG_eq]
    exact ⟨hspan.le.edgeSet_mono, hsf⟩
  exact ⟨hsf, hbase⟩

/-- When `M.bondGraph` is connected, every exhaustive `CuttingTrace` yields a spanning tree of
`M.bondGraph`. -/
theorem CuttingTrace.isSpanningTree {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅) (hconn : M.bondGraph.Connected) :
    G_final.IsSpanningTree M.bondGraph :=
  Graph.isSpanningTree_iff_isSpanningForest_and_connected.mpr
    ⟨(ht.isSpanningForest hempty).1, hconn⟩

end CuttingTrace

/-! ### Kruskal greedy equivalence and step-weight optimality -/

section ContractionBridge

variable {α β : Type*}

theorem stepExtensionMatroid_eq_contract_restrict {M₀ M : Molecule α β} {G : Graph α β}
    {R : Finset β} (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hRB : R ⊆ M.bonds) (hdisj : Disjoint E(G) (R : Set β)) :
    stepExtensionMatroid G M R hdisj =
      (M₀.bondGraph.cycleMatroid ／ E(G)) ↾ (R : Set β) := by
  have hMV : (M.atoms : Set α) ⊆ V(G) := by
    rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
    exact hMle.vertexSet_mono
  have hEG_ind : M₀.bondGraph.cycleMatroid.Indep E(G) := by
    rw [Graph.cycleMatroid_indep_iff, ← eq_restrict_of_isSpanningSubgraph hGspan]
    exact ⟨hGspan.le.edgeSet_mono, hGF⟩
  have hRB' : (R : Set β) ⊆ (M.bonds : Set β) := Finset.coe_subset.mpr hRB
  have haug_ind : (augmentGraph G M (R : Set β) hdisj).cycleMatroid.Indep E(G) := by
    rw [Graph.cycleMatroid_indep_iff, edgeSet_augmentGraph hdisj hRB',
      augmentGraph_restrict_left hdisj hMV]
    exact ⟨Set.subset_union_left, hGF⟩
  refine Matroid.ext_indep ?_ fun I hI ↦ ?_
  · rw [stepExtensionMatroid_ground hdisj, Matroid.restrict_ground_eq]
  · have hIR : I ⊆ (R : Set β) := by
      rwa [stepExtensionMatroid_ground hdisj] at hI
    rw [stepExtensionMatroid, Matroid.restrict_indep_iff, Matroid.restrict_indep_iff,
      haug_ind.contract_indep_iff, hEG_ind.contract_indep_iff]
    have haug_eq : augmentGraph G M (R : Set β) hdisj =
        M₀.bondGraph.restrict (E(G) ∪ (R : Set β)) :=
      augmentGraph_eq_restrict hGspan hMle hRB' hdisj
    rw [haug_eq, Graph.cycleMatroid_restrict (Set.union_subset hGspan.le.edgeSet_mono
      (hRB'.trans (by rw [← Molecule.edgeSet_bondGraph]; exact hMle.edgeSet_mono))),
      Matroid.restrict_indep_iff]
    constructor
    · rintro ⟨⟨hIdisj, hI_ind, _⟩, -⟩
      exact ⟨⟨hIdisj, hI_ind⟩, hIR⟩
    · rintro ⟨⟨hIdisj, hI_ind⟩, -⟩
      exact ⟨⟨hIdisj, hI_ind, Set.union_subset (hIR.trans Set.subset_union_right)
        Set.subset_union_left⟩, hIR⟩

end ContractionBridge

section KruskalEquivalence

variable {β : Type*}

private lemma greedyFinsetOn_finCongr (M : Matroid β) (U : Finset β) {n₁ n₂ : ℕ}
    (hn : n₁ = n₂) (σ : Fin n₂ ≃ ↥U) :
    M.greedyFinsetOn U ((finCongr hn).trans σ) = M.greedyFinsetOn U σ := by
  subst hn
  have heq : (finCongr rfl).trans σ = σ := by ext i; rfl
  rw [heq]

private lemma exists_kruskal_equiv_congr (N : Matroid β) {U V : Finset β} (hUV : U = V)
    (σ : Fin U.card ≃ ↥U) :
    ∃ τ : Fin V.card ≃ ↥V, N.greedyFinsetOn V τ = N.greedyFinsetOn U σ ∧
      ∀ k : Fin V.card, (τ k : β) = (σ (finCongr (congrArg Finset.card hUV.symm) k) : β) := by
  subst hUV
  exact ⟨σ, rfl, fun _ ↦ rfl⟩

private def appendEquiv_step [DecidableEq β] {U U₁ U₂ : Finset β} (hU : U = U₁ ∪ U₂)
    (hdisj : Disjoint U₁ U₂) (σ₁ : Fin U₁.card ≃ ↥U₁) (σ₂ : Fin U₂.card ≃ ↥U₂) :
    Σ' (_hcard : U₁.card + U₂.card = U.card) (σ : Fin (U₁.card + U₂.card) ≃ ↥U),
      (∀ i : Fin U₁.card, (σ (Fin.castAdd U₂.card i) : β) = (σ₁ i : β)) ∧
      (∀ j : Fin U₂.card, (σ (Fin.natAdd U₁.card j) : β) = (σ₂ j : β)) := by
  have hcard : U₁.card + U₂.card = U.card := by
    rw [hU, Finset.card_union_of_disjoint hdisj]
  let eSum : Fin U₁.card ⊕ Fin U₂.card ≃ Fin (U₁.card + U₂.card) := finSumFinEquiv
  let eSet : ↥U₁ ⊕ ↥U₂ ≃ ↥U :=
    { toFun := Sum.elim
        (fun x ↦ ⟨x.1, hU ▸ Finset.mem_union_left U₂ x.2⟩)
        (fun y ↦ ⟨y.1, hU ▸ Finset.mem_union_right U₁ y.2⟩)
      invFun := fun z ↦
        if hz : z.1 ∈ U₁ then Sum.inl ⟨z.1, hz⟩
        else Sum.inr ⟨z.1, (Finset.mem_union.mp (hU ▸ z.2)).resolve_left hz⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hy : y.1 ∉ U₁ := Finset.disjoint_right.mp hdisj y.2
          simp [hy]
      right_inv := fun z ↦ by
        by_cases hz : z.1 ∈ U₁ <;> simp [hz] }
  let σ : Fin (U₁.card + U₂.card) ≃ ↥U := (eSum.symm.trans (Equiv.sumCongr σ₁ σ₂)).trans eSet
  refine ⟨hcard, σ, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi : eSum.symm (Fin.castAdd U₂.card i) = Sum.inl i := by
      apply eSum.injective
      simp [eSum, finSumFinEquiv_apply_left]
    simp [σ, hi, eSet]
  · have hj : eSum.symm (Fin.natAdd U₁.card j) = Sum.inr j := by
      apply eSum.injective
      simp [eSum, finSumFinEquiv_apply_right]
    simp [σ, hj, eSet]

private lemma appendEquiv_mem_cases {U U₁ U₂ : Finset β}
    {σ₀ : Fin (U₁.card + U₂.card) ≃ ↥U}
    {σ₁ : Fin U₁.card ≃ ↥U₁} {σ₂ : Fin U₂.card ≃ ↥U₂}
    (hσ₁ : ∀ i : Fin U₁.card, (σ₀ (Fin.castAdd U₂.card i) : β) = (σ₁ i : β))
    (hσ₂ : ∀ j : Fin U₂.card, (σ₀ (Fin.natAdd U₁.card j) : β) = (σ₂ j : β))
    (hcard : U₁.card + U₂.card = U.card) (k : Fin U.card) :
    (∃ hk : k.val < U₁.card,
      (σ₀ (finCongr hcard.symm k) : β) = (σ₁ ⟨k.val, hk⟩ : β)) ∨
    (∃ hk : k.val - U₁.card < U₂.card,
      U₁.card ≤ k.val ∧
      (σ₀ (finCongr hcard.symm k) : β) = (σ₂ ⟨k.val - U₁.card, hk⟩ : β)) := by
  let m : Fin (U₁.card + U₂.card) := finCongr hcard.symm k
  have hm_val : m.val = k.val := finCongr_apply_coe hcard.symm k
  by_cases hlt : k.val < U₁.card
  · left
    refine ⟨hlt, ?_⟩
    have hm_eq : m = Fin.castAdd U₂.card ⟨k.val, hlt⟩ := Fin.ext hm_val
    change (σ₀ m : β) = _
    rw [hm_eq, hσ₁ ⟨k.val, hlt⟩]
  · right
    have hge : U₁.card ≤ k.val := Nat.le_of_not_lt hlt
    have hlt2 : k.val - U₁.card < U₂.card := by
      have hklt : m.val < U₁.card + U₂.card := m.isLt
      omega
    refine ⟨hlt2, hge, ?_⟩
    have hm_eq : m = Fin.natAdd U₁.card ⟨k.val - U₁.card, hlt2⟩ := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    change (σ₀ m : β) = _
    rw [hm_eq, hσ₂ ⟨k.val - U₁.card, hlt2⟩]

private def greedyFinsetOn_step_of_maximal_with (N : Matroid β) {R K : Finset β}
    [DecidableEq β] (hKR : K ⊆ R) (hK_ind : N.Indep (K : Set β))
    (hK_max : ∀ e ∈ R \ K, ¬ N.Indep ((insert e K : Finset β) : Set β))
    (σ₁ : Fin K.card ≃ ↥K) (σ₂ : Fin (R \ K).card ≃ ↥(R \ K)) :
    Σ' (σ : Fin R.card ≃ ↥R), N.greedyFinsetOn R σ = K ∧
      ((∀ k : Fin R.card,
        (∃ hk : k.val < K.card, (σ k : β) = (σ₁ ⟨k.val, hk⟩ : β)) ∨
        (∃ hk : k.val - K.card < (R \ K).card,
          K.card ≤ k.val ∧ (σ k : β) = (σ₂ ⟨k.val - K.card, hk⟩ : β)))) := by
  let U₁ := K
  let U₂ := R \ K
  have hU : R = U₁ ∪ U₂ := (Finset.union_sdiff_of_subset hKR).symm
  have hdisj : Disjoint U₁ U₂ := disjoint_sdiff_self_right
  obtain ⟨hcard, σ0, hσ₁, hσ₂⟩ := appendEquiv_step hU hdisj σ₁ σ₂
  let σ : Fin R.card ≃ ↥R := (finCongr hcard.symm).trans σ0
  let emb₁ : Fin U₁.card ↪ β := ⟨fun i ↦ (σ₁ i : β), fun i₁ i₂ h ↦ σ₁.injective (Subtype.ext h)⟩
  have hemb₁ : ∀ i : Fin U₁.card, emb₁ i = (σ₁ i : β) := fun _ ↦ rfl
  have hpref : ∀ j : ℕ, (hj : j ≤ U₁.card) →
      (greedyChain {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)}
        σ0 ⟨j, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right _ _))⟩).map (.subtype _) =
      (Finset.univ.filter (fun i : Fin U₁.card ↦ i.val < j)).map emb₁ := by
    intro j hj
    induction j with
    | zero => simp [Finset.filter_false]
    | succ j ih =>
      have hj' : j ≤ U₁.card := Nat.le_of_succ_le hj
      have ih' := ih hj'
      let jU : Fin (U₁.card + U₂.card) := Fin.castAdd U₂.card ⟨j, hj⟩
      let cU := greedyChain {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)}
        σ0 jU.castSucc
      have hcast : (⟨j, Nat.lt_succ_of_le (hj'.trans (Nat.le_add_right _ _))⟩ :
          Fin (U₁.card + U₂.card + 1)) = jU.castSucc := Fin.ext rfl
      have hsucc : (⟨j + 1, Nat.lt_succ_of_le (hj.trans (Nat.le_add_right _ _))⟩ :
          Fin (U₁.card + U₂.card + 1)) = jU.succ := Fin.ext rfl
      have hcEq : cU.map (.subtype _) =
          (Finset.univ.filter (fun i : Fin U₁.card ↦ i.val < j)).map emb₁ := by
        simpa only [cU, hcast] using ih'
      have hcSub : cU.map (.subtype _) ⊆ K := by
        rw [hcEq]
        intro x hx
        rw [Finset.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact (σ₁ i).2
      have hcond : insert (σ0 jU) cU ∈
          {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)} := by
        rw [Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff]
        refine hK_ind.subset ?_
        rw [Finset.coe_insert, Set.image_insert_eq, hσ₁ ⟨j, hj⟩]
        rintro x (rfl | ⟨y, hy, rfl⟩)
        · exact Finset.mem_coe.mpr (σ₁ ⟨j, hj⟩).2
        · exact Finset.mem_coe.mpr (hcSub (Finset.mem_map.mpr ⟨y, hy, rfl⟩))
      rw [hsucc, greedyChain_succ_of_mem hcond, Finset.map_insert,
        Function.Embedding.coe_subtype, hcEq, hσ₁ ⟨j, hj⟩]
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, hemb₁]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr ⟨i, hlt, rfl⟩
        · left; exact congrArg (fun k : Fin U₁.card ↦ (σ₁ k : β)) (Fin.ext heq)
  have hK_at_n1 :
      (greedyChain {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)}
        σ0 ⟨U₁.card, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩).map (.subtype _) = K := by
    rw [hpref U₁.card le_rfl]
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, hemb₁]
    constructor
    · rintro ⟨i, -, rfl⟩; exact (σ₁ i).2
    · intro hx; exact ⟨σ₁.symm ⟨x, hx⟩, (σ₁.symm ⟨x, hx⟩).isLt, by simp⟩
  have hsuf : ∀ k : ℕ, (hk : k ≤ U₂.card) →
      (greedyChain {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)}
        σ0 ⟨U₁.card + k, Nat.lt_succ_of_le (Nat.add_le_add_left hk U₁.card)⟩).map (.subtype _) =
      K := by
    intro k hk
    induction k with
    | zero => simpa using hK_at_n1
    | succ k ih =>
      have hk' : k ≤ U₂.card := Nat.le_of_succ_le hk
      have ih' := ih hk'
      let jU : Fin (U₁.card + U₂.card) := Fin.natAdd U₁.card ⟨k, hk⟩
      let cU := greedyChain {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)}
        σ0 jU.castSucc
      have hcast : (⟨U₁.card + k, Nat.lt_succ_of_le (Nat.add_le_add_left hk' U₁.card)⟩ :
          Fin (U₁.card + U₂.card + 1)) = jU.castSucc := by apply Fin.ext; simp [jU]
      have hsucc : (⟨U₁.card + (k + 1), Nat.lt_succ_of_le (Nat.add_le_add_left hk U₁.card)⟩ :
          Fin (U₁.card + U₂.card + 1)) = jU.succ := by apply Fin.ext; simp [jU]; omega
      have hcEq : cU.map (.subtype _) = K := by simpa only [cU, hcast] using ih'
      have hnot_ind : insert (σ0 jU) cU ∉
          {S : Finset ↥R | (N.restrictSubtype (R : Set β)).Indep (S : Set ↥R)} := by
        rw [Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff,
          Finset.coe_insert, Set.image_insert_eq, hσ₂ ⟨k, hk⟩]
        have hmap_cU : Subtype.val '' (cU : Set ↥R) = (K : Set β) := by
          rw [← Function.Embedding.coe_subtype (p := (· ∈ R)), ← Finset.coe_map, hcEq]
        erw [hmap_cU, ← Finset.coe_insert]
        exact hK_max _ (σ₂ ⟨k, hk⟩).2
      rw [hsucc, greedyChain_succ_of_notMem hnot_ind]
      exact hcEq
  refine ⟨σ, ?_, fun k ↦ ?_⟩
  · rw [greedyFinsetOn_finCongr N R hcard.symm σ0]
    simpa [Matroid.greedyFinsetOn_def, greedyFinset_def, Fin.last] using hsuf U₂.card le_rfl
  · exact appendEquiv_mem_cases hσ₁ hσ₂ hcard k

private lemma greedyFinsetOn_step_of_maximal (N : Matroid β) {R K : Finset β}
    [DecidableEq β] (hKR : K ⊆ R) (hK_ind : N.Indep (K : Set β))
    (hK_max : ∀ e ∈ R \ K, ¬ N.Indep ((insert e K : Finset β) : Set β)) :
    ∃ σ : Fin R.card ≃ ↥R, N.greedyFinsetOn R σ = K := by
  have hc₁ : K.card = Fintype.card ↥K := (Fintype.card_coe K).symm
  have hc₂ : (R \ K).card = Fintype.card ↥(R \ K) := (Fintype.card_coe (R \ K)).symm
  let σ₁ : Fin K.card ≃ ↥K := (finCongr hc₁).trans (Fintype.equivFin ↥K).symm
  let σ₂ : Fin (R \ K).card ≃ ↥(R \ K) := (finCongr hc₂).trans (Fintype.equivFin ↥(R \ K)).symm
  exact ⟨(greedyFinsetOn_step_of_maximal_with N hKR hK_ind hK_max σ₁ σ₂).1,
    (greedyFinsetOn_step_of_maximal_with N hKR hK_ind hK_max σ₁ σ₂).2.1⟩

private lemma mem_foldr_union_iff [DecidableEq β] (L : List (Finset β)) (e : β) :
    e ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ i : ℕ, ∃ hlen : i < L.length, e ∈ L[i] := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.length_cons]
    constructor
    · rintro (ha | ⟨i, hlen, hi⟩)
      · exact ⟨0, Nat.zero_lt_succ _, ha⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hlen, hi⟩
    · rintro ⟨i, hlen, hi⟩
      cases i with
      | zero => exact Or.inl hi
      | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hlen, hi⟩

variable {α : Type*} [DecidableEq α] [DecidableEq β]

/-- **Kruskal equivalence for arbitrary cutting traces**: for any `CuttingTrace M G steps G_final`
satisfying the trace invariants, let `U` be the union of removed bonds along `steps`. Then there
exists an ordering `σ : Fin U.card ≃ ↥U` compatible with the step partition such that the edges
added by the trace equal `(M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn U σ`, and such that
any cost `c : β → ℝ` that is constant on each step's removed bonds and nondecreasing along `steps`
is monotone along `σ`. -/
theorem CuttingTrace.exists_kruskal_order {M₀ M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : CuttingTrace M G steps G_final)
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hdisjM : Disjoint E(G) (M.bonds : Set β)) :
    let U : Finset β := (stepRemovedBonds M steps).foldr (· ∪ ·) ∅
    ∃ σ : Fin U.card ≃ ↥U,
      E(G_final) =
        E(G) ∪ ((M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn U σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k))) := by
  revert hMle hGspan hGF hdisjM
  induction ht with
  | nil M G =>
    intro hMle hGspan hGF hdisjM U
    have hempty : (stepRemovedBonds M []).foldr (· ∪ ·) (∅ : Finset β) = ∅ := rfl
    let σ₀ : Fin (∅ : Finset β).card ≃ ↥(∅ : Finset β) :=
      { toFun := fun i ↦ Fin.elim0 i
        invFun := fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ False.elim (Finset.notMem_empty x.1 x.2) }
    obtain ⟨τ, hτ_eq, _⟩ := exists_kruskal_equiv_congr (M₀.bondGraph.cycleMatroid ／ E(G))
      hempty.symm σ₀
    refine ⟨τ, ?_, fun w _ c _ a _ _ ↦ ?_⟩
    · rw [hτ_eq]
      have hsub : (M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn ∅ σ₀ = ∅ :=
        Finset.subset_empty.mp (Matroid.greedyFinsetOn_subset _ _ _)
      rw [hsub, Finset.coe_empty, Set.union_empty]
    · have ha : a.val < U.card := a.isLt
      simp only [U, hempty, Finset.card_empty] at ha
      omega
  | cons M G S rest K hKsub hKdisj hKforest hKmax G_final htail ih =>
    intro hMle hGspan hGF hdisjM U
    set G' := augmentGraph G M (K : Set β) hKdisj
    obtain ⟨hKB, _, hG'span, hM'le, hMV, hdisj'⟩ :=
      cuttingTrace_step_invariants hKsub hKdisj hMle hGspan hdisjM
    obtain ⟨σ_tail, hE_tail, hmono_tail⟩ := ih hM'le hG'span hKforest hdisj'
    let R := M.removedBonds S
    let U_tail := (stepRemovedBonds (M.cutAtoms S) rest).foldr (· ∪ ·) ∅
    have hUeq : (stepRemovedBonds M (S :: rest)).foldr (· ∪ ·) ∅ = R ∪ U_tail := rfl
    have hdisjRU : Disjoint R U_tail :=
      foldr_union_stepRemovedBonds_disjoint_removedBonds M S rest
    have hdisjR : Disjoint E(G) (R : Set β) :=
      hdisjM.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
    let N₀ := M₀.bondGraph.cycleMatroid ／ E(G)
    have hstepMat : stepExtensionMatroid G M R hdisjR = N₀ ↾ (R : Set β) :=
      stepExtensionMatroid_eq_contract_restrict hMle hGspan hGF
        (M.removedBonds_subset_bonds S) hdisjR
    have hK_ind_N₀ : N₀.Indep (K : Set β) := by
      have hK_ind_step : (stepExtensionMatroid G M R hdisjR).Indep (K : Set β) :=
        (stepExtensionMatroid_indep_iff hGF hMV hdisjR (M.removedBonds_subset_bonds S)).mpr
          ⟨hKsub, hKdisj, hKforest⟩
      rw [hstepMat, Matroid.restrict_indep_iff] at hK_ind_step
      exact hK_ind_step.1
    have hK_max_N₀ : ∀ e ∈ R \ K, ¬ N₀.Indep ((insert e K : Finset β) : Set β) := by
      intro e he hN₀ind
      rw [Finset.mem_sdiff] at he
      have hins_sub : insert e K ⊆ R := Finset.insert_subset he.1 hKsub
      have hstep_ind : (stepExtensionMatroid G M R hdisjR).Indep
          ((insert e K : Finset β) : Set β) := by
        rw [hstepMat, Matroid.restrict_indep_iff]
        exact ⟨hN₀ind, Finset.coe_subset.mpr hins_sub⟩
      obtain ⟨hdisj_ins', hF_ins⟩ :=
        ((stepExtensionMatroid_indep_iff hGF hMV hdisjR (M.removedBonds_subset_bonds S)).mp
          hstep_ind).2
      exact hKmax e (Finset.mem_sdiff.mpr he) hdisj_ins' hF_ins
    obtain ⟨σ_head, hgreedy_head⟩ := greedyFinsetOn_step_of_maximal N₀ hKsub hK_ind_N₀ hK_max_N₀
    obtain ⟨hcard, σ0, hσ₁, hσ₂⟩ := appendEquiv_step hUeq hdisjRU σ_head σ_tail
    let σ : Fin U.card ≃ ↥U := (finCongr hcard.symm).trans σ0
    refine ⟨σ, ?_, ?_⟩
    · have hsplit := greedyFinsetOn_split N₀ hdisjRU σ0 σ_head σ_tail hσ₁ hσ₂
      dsimp only at hsplit
      have hgr_eq : N₀.greedyFinsetOn U σ =
          K ∪ (N₀ ／ (K : Set β)).greedyFinsetOn U_tail σ_tail := by
        rw [show σ = (finCongr hcard.symm).trans σ0 from rfl,
          greedyFinsetOn_finCongr N₀ _ hcard.symm σ0, hsplit, hgreedy_head]
      have hN₀K : N₀ ／ (K : Set β) = M₀.bondGraph.cycleMatroid ／ E(G') := by
        rw [show N₀ = M₀.bondGraph.cycleMatroid ／ E(G) from rfl,
          Matroid.contract_contract, edgeSet_augmentGraph hKdisj hKB]
      rw [hgr_eq, hN₀K, Finset.coe_union, ← Set.union_assoc,
        ← edgeSet_augmentGraph hKdisj hKB]
      exact hE_tail
    · intro w hw c hc a b hab
      dsimp only
      have hca := appendEquiv_mem_cases hσ₁ hσ₂ hcard a
      have hcb := appendEquiv_mem_cases hσ₁ hσ₂ hcard b
      have hval_ab : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
      have hc0 : ∀ e ∈ R, c e = w 0 := fun e he ↦
        hc 0 (by simp [stepRemovedBonds_cons]) e he
      have hc_tail : ∀ i, ∀ hlen : i < (stepRemovedBonds (M.cutAtoms S) rest).length,
          ∀ e ∈ (stepRemovedBonds (M.cutAtoms S) rest)[i], c e = w (i + 1) :=
        fun i hlen e he ↦ hc (i + 1) (by simpa [stepRemovedBonds_cons] using hlen) e he
      let w' : ℕ → ℝ := fun i ↦ w (i + 1)
      have hw' : Monotone w' := fun i j hij ↦ hw (Nat.add_le_add_right hij 1)
      rcases hca with ⟨ha1, hσa⟩ | ⟨ha2, ha_ge, hσa⟩ <;>
        rcases hcb with ⟨hb1, hσb⟩ | ⟨hb2, hb_ge, hσb⟩
      · have he_a : (σ a : β) ∈ R := by
          change (σ0 (finCongr hcard.symm a) : β) ∈ R
          rw [hσa]; exact (σ_head ⟨a.val, ha1⟩).2
        have he_b : (σ b : β) ∈ R := by
          change (σ0 (finCongr hcard.symm b) : β) ∈ R
          rw [hσb]; exact (σ_head ⟨b.val, hb1⟩).2
        rw [hc0 _ he_a, hc0 _ he_b]
      · have he_a : (σ a : β) ∈ R := by
          change (σ0 (finCongr hcard.symm a) : β) ∈ R
          rw [hσa]; exact (σ_head ⟨a.val, ha1⟩).2
        have he_b : (σ b : β) ∈ U_tail := by
          change (σ0 (finCongr hcard.symm b) : β) ∈ U_tail
          rw [hσb]; exact (σ_tail ⟨b.val - R.card, hb2⟩).2
        obtain ⟨j, hjlen, he_bj⟩ := (mem_foldr_union_iff _ _).mp he_b
        rw [hc0 _ he_a, hc_tail j hjlen _ he_bj]
        exact hw (Nat.zero_le _)
      · omega
      · have heq_a : c (σ a) = c (σ_tail ⟨a.val - R.card, ha2⟩) := by
          change c (σ0 (finCongr hcard.symm a) : β) = _
          rw [hσa]
        have heq_b : c (σ b) = c (σ_tail ⟨b.val - R.card, hb2⟩) := by
          change c (σ0 (finCongr hcard.symm b) : β) = _
          rw [hσb]
        rw [heq_a, heq_b]
        exact hmono_tail w' hw' c hc_tail (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hval_ab R.card))

/-- **Cost-adaptive Kruskal equivalence**: given an arbitrary weight function `c : β → ℝ` that
orders steps nondecreasingly (`stepRemovedBonds[i]` precedes `stepRemovedBonds[j]` for `i < j`) and
orders accepted edges (`E(G_final)`) before rejected edges within each step (`∀ e₁ ∈ R ∩ E(G_final),
∀ e₂ ∈ R \ E(G_final), c e₁ ≤ c e₂`), there exists a `c`-monotone enumeration `σ` realizing
`G_final` as `(M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn U σ`. -/
theorem CuttingTrace.exists_kruskal_order_of_cost {M₀ M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : CuttingTrace M G steps G_final)
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hdisjM : Disjoint E(G) (M.bonds : Set β))
    (c : β → ℝ)
    (hstep_mono : ∀ i j, i < j →
      ∀ hi : i < (stepRemovedBonds M steps).length,
      ∀ hj : j < (stepRemovedBonds M steps).length,
      ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
      ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂)
    (hintra : ∀ R ∈ stepRemovedBonds M steps,
      ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) :
    let U : Finset β := (stepRemovedBonds M steps).foldr (· ∪ ·) ∅
    ∃ σ : Fin U.card ≃ ↥U,
      E(G_final) =
        E(G) ∪ ((M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn U σ : Set β) ∧
      Monotone (fun k ↦ c (σ k)) := by
  revert hMle hGspan hGF hdisjM hstep_mono hintra
  induction ht with
  | nil M G =>
    intro hMle hGspan hGF hdisjM hstep_mono hintra U
    have hempty : (stepRemovedBonds M []).foldr (· ∪ ·) (∅ : Finset β) = ∅ := rfl
    let σ₀ : Fin (∅ : Finset β).card ≃ ↥(∅ : Finset β) :=
      { toFun := fun i ↦ Fin.elim0 i
        invFun := fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ False.elim (Finset.notMem_empty x.1 x.2) }
    obtain ⟨τ, hτ_eq, _⟩ := exists_kruskal_equiv_congr (M₀.bondGraph.cycleMatroid ／ E(G))
      hempty.symm σ₀
    refine ⟨τ, ?_, fun a _ _ ↦ ?_⟩
    · rw [hτ_eq]
      have hsub : (M₀.bondGraph.cycleMatroid ／ E(G)).greedyFinsetOn ∅ σ₀ = ∅ :=
        Finset.subset_empty.mp (Matroid.greedyFinsetOn_subset _ _ _)
      rw [hsub, Finset.coe_empty, Set.union_empty]
    · have ha : a.val < U.card := a.isLt
      simp only [U, hempty, Finset.card_empty] at ha
      omega
  | cons M G S rest K hKsub hKdisj hKforest hKmax G_final htail ih =>
    intro hMle hGspan hGF hdisjM hstep_mono hintra U
    set G' := augmentGraph G M (K : Set β) hKdisj
    obtain ⟨hKB, _, hG'span, hM'le, hMV, hdisj'⟩ :=
      cuttingTrace_step_invariants hKsub hKdisj hMle hGspan hdisjM
    have hstep_tail : ∀ i j, i < j →
        ∀ hi : i < (stepRemovedBonds (M.cutAtoms S) rest).length,
        ∀ hj : j < (stepRemovedBonds (M.cutAtoms S) rest).length,
        ∀ e₁ ∈ (stepRemovedBonds (M.cutAtoms S) rest)[i],
        ∀ e₂ ∈ (stepRemovedBonds (M.cutAtoms S) rest)[j], c e₁ ≤ c e₂ :=
      fun i j hij hi hj e₁ he₁ e₂ he₂ ↦
        hstep_mono (i + 1) (j + 1) (Nat.succ_lt_succ hij)
          (by simpa [stepRemovedBonds_cons] using hi)
          (by simpa [stepRemovedBonds_cons] using hj) e₁ he₁ e₂ he₂
    have hintra_tail : ∀ R' ∈ stepRemovedBonds (M.cutAtoms S) rest,
        ∀ e₁ ∈ R', e₁ ∈ E(G_final) → ∀ e₂ ∈ R', e₂ ∉ E(G_final) → c e₁ ≤ c e₂ :=
      fun R' hmem e₁ he₁R he₁G e₂ he₂R he₂G ↦
        hintra R' (by simp [stepRemovedBonds_cons, hmem]) e₁ he₁R he₁G e₂ he₂R he₂G
    obtain ⟨σ_tail, hE_tail, hmono_tail⟩ := ih hM'le hG'span hKforest hdisj' hstep_tail hintra_tail
    let R := M.removedBonds S
    let U_tail := (stepRemovedBonds (M.cutAtoms S) rest).foldr (· ∪ ·) ∅
    have hUeq : (stepRemovedBonds M (S :: rest)).foldr (· ∪ ·) ∅ = R ∪ U_tail := rfl
    have hdisjRU : Disjoint R U_tail :=
      foldr_union_stepRemovedBonds_disjoint_removedBonds M S rest
    have hdisjR : Disjoint E(G) (R : Set β) :=
      hdisjM.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
    let N₀ := M₀.bondGraph.cycleMatroid ／ E(G)
    have hstepMat : stepExtensionMatroid G M R hdisjR = N₀ ↾ (R : Set β) :=
      stepExtensionMatroid_eq_contract_restrict hMle hGspan hGF
        (M.removedBonds_subset_bonds S) hdisjR
    have hK_ind_N₀ : N₀.Indep (K : Set β) := by
      have hK_ind_step : (stepExtensionMatroid G M R hdisjR).Indep (K : Set β) :=
        (stepExtensionMatroid_indep_iff hGF hMV hdisjR (M.removedBonds_subset_bonds S)).mpr
          ⟨hKsub, hKdisj, hKforest⟩
      rw [hstepMat, Matroid.restrict_indep_iff] at hK_ind_step
      exact hK_ind_step.1
    have hK_max_N₀ : ∀ e ∈ R \ K, ¬ N₀.Indep ((insert e K : Finset β) : Set β) := by
      intro e he hN₀ind
      rw [Finset.mem_sdiff] at he
      have hins_sub : insert e K ⊆ R := Finset.insert_subset he.1 hKsub
      have hstep_ind : (stepExtensionMatroid G M R hdisjR).Indep
          ((insert e K : Finset β) : Set β) := by
        rw [hstepMat, Matroid.restrict_indep_iff]
        exact ⟨hN₀ind, Finset.coe_subset.mpr hins_sub⟩
      obtain ⟨hdisj_ins', hF_ins⟩ :=
        ((stepExtensionMatroid_indep_iff hGF hMV hdisjR (M.removedBonds_subset_bonds S)).mp
          hstep_ind).2
      exact hKmax e (Finset.mem_sdiff.mpr he) hdisj_ins' hF_ins
    obtain ⟨τ₁, hτ₁_mono⟩ := exists_equiv_monotone (fun x : ↥K ↦ c x.1)
    obtain ⟨τ₂, hτ₂_mono⟩ := exists_equiv_monotone (fun x : ↥(R \ K) ↦ c x.1)
    let σ₁ : Fin K.card ≃ ↥K := (finCongr (Fintype.card_coe K).symm).trans τ₁
    let σ₂ : Fin (R \ K).card ≃ ↥(R \ K) := (finCongr (Fintype.card_coe (R \ K)).symm).trans τ₂
    have hσ₁_mono : Monotone (fun i : Fin K.card ↦ c (σ₁ i : β)) := fun i j hij ↦
      hτ₁_mono (Fin.le_iff_val_le_val.mpr (by
        simp only [finCongr_apply_coe]
        exact Fin.le_iff_val_le_val.mp hij))
    have hσ₂_mono : Monotone (fun i : Fin (R \ K).card ↦ c (σ₂ i : β)) := fun i j hij ↦
      hτ₂_mono (Fin.le_iff_val_le_val.mpr (by
        simp only [finCongr_apply_coe]
        exact Fin.le_iff_val_le_val.mp hij))
    obtain ⟨σ_head, hgreedy_head, hhead_cases⟩ :=
      greedyFinsetOn_step_of_maximal_with N₀ hKsub hK_ind_N₀ hK_max_N₀ σ₁ σ₂
    have hmono_head : Monotone (fun i : Fin R.card ↦ c (σ_head i : β)) := by
      intro i j hij
      dsimp only
      have hle_val : i.val ≤ j.val := Fin.le_iff_val_le_val.mp hij
      rcases hhead_cases i with ⟨hi1, hσi⟩ | ⟨hi2, hi_ge, hσi⟩ <;>
        rcases hhead_cases j with ⟨hj1, hσj⟩ | ⟨hj2, hj_ge, hσj⟩
      · rw [hσi, hσj]; exact hσ₁_mono (Fin.mk_le_mk.mpr hle_val)
      · rw [hσi, hσj]
        have hx₁G : (σ₁ ⟨i.val, hi1⟩ : β) ∈ E(G_final) := by
          rw [hE_tail, edgeSet_augmentGraph hKdisj hKB]
          exact Or.inl (Or.inr (σ₁ ⟨i.val, hi1⟩).2)
        have hx₂R := Finset.mem_sdiff.mp (σ₂ ⟨j.val - K.card, hj2⟩).2
        have hx₂G : (σ₂ ⟨j.val - K.card, hj2⟩ : β) ∉ E(G_final) := by
          rw [hE_tail, edgeSet_augmentGraph hKdisj hKB]
          rintro ((hEG | hEK) | hU)
          · exact Set.disjoint_left.mp hdisjR hEG hx₂R.1
          · exact hx₂R.2 hEK
          · exact Finset.disjoint_left.mp hdisjRU hx₂R.1
              (Matroid.greedyFinsetOn_subset _ _ _ hU)
        exact hintra R (by simp [R, stepRemovedBonds_cons])
          _ (hKsub (σ₁ ⟨i.val, hi1⟩).2) hx₁G _ hx₂R.1 hx₂G
      · omega
      · rw [hσi, hσj]
        exact hσ₂_mono (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hle_val K.card))
    obtain ⟨hcard, σ0, hσ₁, hσ₂⟩ := appendEquiv_step hUeq hdisjRU σ_head σ_tail
    let σ : Fin U.card ≃ ↥U := (finCongr hcard.symm).trans σ0
    refine ⟨σ, ?_, ?_⟩
    · have hsplit := greedyFinsetOn_split N₀ hdisjRU σ0 σ_head σ_tail hσ₁ hσ₂
      dsimp only at hsplit
      have hgr_eq : N₀.greedyFinsetOn U σ =
          K ∪ (N₀ ／ (K : Set β)).greedyFinsetOn U_tail σ_tail := by
        rw [show σ = (finCongr hcard.symm).trans σ0 from rfl,
          greedyFinsetOn_finCongr N₀ _ hcard.symm σ0, hsplit, hgreedy_head]
      have hN₀K : N₀ ／ (K : Set β) = M₀.bondGraph.cycleMatroid ／ E(G') := by
        rw [show N₀ = M₀.bondGraph.cycleMatroid ／ E(G) from rfl,
          Matroid.contract_contract, edgeSet_augmentGraph hKdisj hKB]
      rw [hgr_eq, hN₀K, Finset.coe_union, ← Set.union_assoc,
        ← edgeSet_augmentGraph hKdisj hKB]
      exact hE_tail
    · intro a b hab
      dsimp only
      have hca := appendEquiv_mem_cases hσ₁ hσ₂ hcard a
      have hcb := appendEquiv_mem_cases hσ₁ hσ₂ hcard b
      have hval_ab : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
      rcases hca with ⟨ha1, hσa⟩ | ⟨ha2, ha_ge, hσa⟩ <;>
        rcases hcb with ⟨hb1, hσb⟩ | ⟨hb2, hb_ge, hσb⟩
      · have heq_a : c (σ a) = c (σ_head ⟨a.val, ha1⟩) := by
          change c (σ0 (finCongr hcard.symm a) : β) = _
          rw [hσa]
        have heq_b : c (σ b) = c (σ_head ⟨b.val, hb1⟩) := by
          change c (σ0 (finCongr hcard.symm b) : β) = _
          rw [hσb]
        rw [heq_a, heq_b]
        exact hmono_head (Fin.mk_le_mk.mpr hval_ab)
      · have heq_a : c (σ a) = c (σ_head ⟨a.val, ha1⟩) := by
          change c (σ0 (finCongr hcard.symm a) : β) = _
          rw [hσa]
        have heq_b : c (σ b) = c (σ_tail ⟨b.val - R.card, hb2⟩) := by
          change c (σ0 (finCongr hcard.symm b) : β) = _
          rw [hσb]
        have he_a : (σ_head ⟨a.val, ha1⟩ : β) ∈ R := (σ_head ⟨a.val, ha1⟩).2
        have he_b : (σ_tail ⟨b.val - R.card, hb2⟩ : β) ∈ U_tail :=
          (σ_tail ⟨b.val - R.card, hb2⟩).2
        obtain ⟨j, hjlen, he_bj⟩ := (mem_foldr_union_iff _ _).mp he_b
        rw [heq_a, heq_b]
        exact hstep_mono 0 (j + 1) (Nat.zero_lt_succ j) (by simp [stepRemovedBonds_cons])
          (by simpa [stepRemovedBonds_cons] using hjlen) _ he_a _ he_bj
      · omega
      · have heq_a : c (σ a) = c (σ_tail ⟨a.val - R.card, ha2⟩) := by
          change c (σ0 (finCongr hcard.symm a) : β) = _
          rw [hσa]
        have heq_b : c (σ b) = c (σ_tail ⟨b.val - R.card, hb2⟩) := by
          change c (σ0 (finCongr hcard.symm b) : β) = _
          rw [hσb]
        rw [heq_a, heq_b]
        exact hmono_tail (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hval_ab R.card))

/-- **Global Kruskal equivalence & step-weight optimality (`Theorem \ref{main_theorem}` /
`Theorem \ref{thm:Kruskal}`)**: for any exhaustive `CuttingTrace` starting from the edgeless graph
on `M.atoms`, there exists an enumeration `σ : Fin M.bonds.card ≃ ↥M.bonds` such that:
1. `G_final` is a spanning forest of `M.bondGraph` (and a spanning tree whenever
   `M.bondGraph.Connected`),
2. `E(G_final)` equals the Kruskal greedy base
   `(M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β)`, and
3. for any monotone step-weight sequence `w : ℕ → ℝ` and edge cost `c` taking value `w i` on
   `(stepRemovedBonds M steps)[i]`, `G_final` minimizes `∑ e ∈ B, c e` over all bases `B`
   (i.e. all spanning forests / spanning trees) of `M.bondGraph.cycleMatroid`. -/
theorem CuttingTrace.trace_eq_kruskalGreedy {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅) :
    ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨hG0_span, hG0_F, hG0_disj⟩ := noEdge_init_invariants M
  obtain ⟨σ₀, hE₀, hmono₀⟩ := ht.exists_kruskal_order le_rfl hG0_span hG0_F hG0_disj
  have hUeq : (stepRemovedBonds M steps).foldr (· ∪ ·) ∅ = M.bonds :=
    (bonds_eq_biUnion_stepRemovedBonds M steps hempty).2.symm
  rw [Graph.edgeSet_noEdge, Set.empty_union, Matroid.contract_empty] at hE₀
  obtain ⟨σ, hgr, hσ_val⟩ := exists_kruskal_equiv_congr M.bondGraph.cycleMatroid hUeq σ₀
  have hsf := (ht.isSpanningForest hempty).1
  refine ⟨σ, hsf, fun hconn ↦ ht.isSpanningTree hempty hconn, ?_, fun w hw c hc ↦ ?_⟩
  · rw [hE₀, hgr]
  · have hmono : Monotone (fun k ↦ c (σ k)) := by
      intro i j hij
      dsimp only
      rw [hσ_val i, hσ_val j]
      exact hmono₀ w hw c hc (Fin.le_iff_val_le_val.mpr (by
        simp only [finCongr_apply_coe]
        exact Fin.le_iff_val_le_val.mp hij))
    refine ⟨hmono, fun B hB ↦ ?_⟩
    have hE_sub : M.bondGraph.cycleMatroid.E ⊆ (M.bonds : Set β) := by
      rw [Graph.cycleMatroid_ground, Molecule.edgeSet_bondGraph]
    exact M.bondGraph.cycleMatroid.sum_greedyFinsetOn_le_sum_of_isBase hE_sub hmono hB

/-- **Minimum-weight spanning-tree optimality for priority-compatible edge costs**: for any
exhaustive `CuttingTrace` and any edge cost `c : β → ℝ` that is nondecreasing across steps and
prefers accepted edges (`E(G_final)`) over rejected edges within each step, there exists an ordering
`σ` realizing `G_final` as `M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ` and minimizing
`∑ e ∈ B, c e` over every base `B` of `M.bondGraph.cycleMatroid`. -/
theorem CuttingTrace.trace_min_weight_of_compatible {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅)
    (c : β → ℝ)
    (hstep_mono : ∀ i j, i < j →
      ∀ hi : i < (stepRemovedBonds M steps).length,
      ∀ hj : j < (stepRemovedBonds M steps).length,
      ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
      ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂)
    (hintra : ∀ R ∈ stepRemovedBonds M steps,
      ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) :
    ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
        ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨hG0_span, hG0_F, hG0_disj⟩ := noEdge_init_invariants M
  obtain ⟨σ₀, hE₀, hmono₀⟩ := ht.exists_kruskal_order_of_cost le_rfl hG0_span hG0_F hG0_disj
    c hstep_mono hintra
  have hUeq : (stepRemovedBonds M steps).foldr (· ∪ ·) ∅ = M.bonds :=
    (bonds_eq_biUnion_stepRemovedBonds M steps hempty).2.symm
  rw [Graph.edgeSet_noEdge, Set.empty_union, Matroid.contract_empty] at hE₀
  obtain ⟨σ, hgr, hσ_val⟩ := exists_kruskal_equiv_congr M.bondGraph.cycleMatroid hUeq σ₀
  refine ⟨σ, by rw [hE₀, hgr], fun B hB ↦ ?_⟩
  have hmono : Monotone (fun k ↦ c (σ k)) := by
    intro i j hij
    dsimp only
    rw [hσ_val i, hσ_val j]
    exact hmono₀ (Fin.le_iff_val_le_val.mpr (by
      simp only [finCongr_apply_coe]
      exact Fin.le_iff_val_le_val.mp hij))
  have hE_sub : M.bondGraph.cycleMatroid.E ⊆ (M.bonds : Set β) := by
    rw [Graph.cycleMatroid_ground, Molecule.edgeSet_bondGraph]
  exact M.bondGraph.cycleMatroid.sum_greedyFinsetOn_le_sum_of_isBase hE_sub hmono hB

end KruskalEquivalence

end Papers.arxiv_2609_38061
