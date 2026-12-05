module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.CardEmbedding

import Mathlib.Tactic.FinCases

/-!
# Two-Colored 3-Graphs, Odd/Even Templates, and Forbidden Local Configurations

This module formalizes the two-colored `3`-uniform hypergraph preliminaries and local colored
configurations in Lean with standard axioms for `arXiv:2606.22828`:

1. **Two-colored `3`-graphs and odd/even bipartite templates**: `TwoColoredThreeGraph`, color
   swapping `TwoColoredThreeGraph.swapColors`, the complete odd-bipartite and even-bipartite
   `3`-graphs `oddTriples` and `evenTriples`, color-preserving homomorphisms `IsColorHom`,
   embeddings `IsColorEmbed`, freeness `IsColorFree`, and labeled copy counts `colorCopyCount`.
2. **Forbidden `5`-vertex and `4`-vertex colored families**: `configP1`, `configP2`, `configP1Sw`,
   `configP2Sw`, `configP`, `configJ1`, `configJ2`, `configJ1Sw`, `configJ2Sw`, `configJ`, and
   explicit fiber-size-at-most-`2` color-preserving homomorphisms `exists_colorHom_configP_configJ`.
3. **Pair-link color decomposition and `\mathcal{J}`-freeness**: `linkA`, `linkB`, `linkAll`,
   color-link cherry embeddings `isColorEmbed_of_linkA_linkB`, and the exact pair-link
   characterization `jFree_iff_linkA_or_linkB_eq_empty`.

## Main declarations

- `Papers.arxiv_2606_22828.TwoColoredThreeGraph`,
  `Papers.arxiv_2606_22828.TwoColoredThreeGraph.swapColors`
- `Papers.arxiv_2606_22828.oddTriples`, `Papers.arxiv_2606_22828.evenTriples`,
  `Papers.arxiv_2606_22828.oddTriples_swap`,
  `Papers.arxiv_2606_22828.complete_sdiff_oddTriples_edges`
- `Papers.arxiv_2606_22828.IsColorHom`, `Papers.arxiv_2606_22828.IsColorEmbed`,
  `Papers.arxiv_2606_22828.IsColorFree`, `Papers.arxiv_2606_22828.colorCopyCount`
- `Papers.arxiv_2606_22828.configP`, `Papers.arxiv_2606_22828.configJ`,
  `Papers.arxiv_2606_22828.exists_colorHom_configP_configJ`
- `Papers.arxiv_2606_22828.linkA`, `Papers.arxiv_2606_22828.linkB`,
  `Papers.arxiv_2606_22828.linkAll`,
  `Papers.arxiv_2606_22828.jFree_iff_linkA_or_linkB_eq_empty`

## Source correspondence

- `main.tex`:
  - `\label{SUBSEC:exact-preliminaries}`: `TwoColoredThreeGraph`, `swapColors`, `oddTriples`,
    `evenTriples`, `IsColorHom`, `IsColorEmbed`, `IsColorFree`, `colorCopyCount`, `configP1`,
    `configP2`, `configP1Sw`, `configP2Sw`, `configP`, `configJ1`, `configJ2`, `configJ1Sw`,
    `configJ2Sw`, `configJ`.
  - `\label{lem:P-to-J-homomorphisms}`: `exists_colorHom_configP_configJ`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2606_22828

/-! ### 1. Two-colored `3`-graphs and odd/even bipartite templates -/

/-- A **two-colored `3`-uniform hypergraph** on a vertex type `V`, equipped with a disjoint finite
bipartition `partA ⊔ partB` covering `V`. -/
@[ext] structure TwoColoredThreeGraph (V : Type*) where
  /-- The underlying `3`-uniform hypergraph. -/
  graph : TauCeti.UniformHypergraph 3 V
  /-- The first vertex color class `A`. -/
  partA : Finset V
  /-- The second vertex color class `B`. -/
  partB : Finset V
  /-- Disjointness of the two vertex color classes. -/
  disjoint_parts : Disjoint partA partB
  /-- Every vertex belongs to `partA` or `partB`. -/
  mem_parts : ∀ v : V, v ∈ partA ∨ v ∈ partB

namespace TwoColoredThreeGraph

variable {V : Type*}

/-- A vertex in `partA` does not belong to `partB`. -/
lemma not_mem_partB_of_mem_partA (L : TwoColoredThreeGraph V) {v : V} (hv : v ∈ L.partA) :
    v ∉ L.partB :=
  Finset.disjoint_left.mp L.disjoint_parts hv

/-- A vertex in `partB` does not belong to `partA`. -/
lemma not_mem_partA_of_mem_partB (L : TwoColoredThreeGraph V) {v : V} (hv : v ∈ L.partB) :
    v ∉ L.partA :=
  Finset.disjoint_right.mp L.disjoint_parts hv

/-- Membership in `partB` is equivalent to non-membership in `partA`. -/
lemma mem_partB_iff_not_mem_partA (L : TwoColoredThreeGraph V) {v : V} :
    v ∈ L.partB ↔ v ∉ L.partA :=
  ⟨L.not_mem_partA_of_mem_partB, fun hv ↦ (L.mem_parts v).resolve_left hv⟩

/-- Membership in `partA` is equivalent to non-membership in `partB`. -/
lemma mem_partA_iff_not_mem_partB (L : TwoColoredThreeGraph V) {v : V} :
    v ∈ L.partA ↔ v ∉ L.partB :=
  ⟨L.not_mem_partB_of_mem_partA, fun hv ↦ (L.mem_parts v).resolve_right hv⟩

/-- On a finite vertex type, `partA ∪ partB` covers `Finset.univ`. -/
@[simp, grind =] lemma partA_union_partB [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) : L.partA ∪ L.partB = Finset.univ := by
  ext v; simp [L.mem_parts v]

/-- On a finite vertex type, the color class sizes sum to `Fintype.card V`. -/
@[simp, grind =] lemma card_partA_add_card_partB [Fintype V] (L : TwoColoredThreeGraph V) :
    #L.partA + #L.partB = Fintype.card V := by
  classical
  rw [← card_union_of_disjoint L.disjoint_parts, L.partA_union_partB, card_univ]

/-- The color-swapped two-colored `3`-graph `G^{\mathrm{sw}} = (V, E, B, A)` obtained by
interchanging `partA` and `partB`. -/
def swapColors (G : TwoColoredThreeGraph V) : TwoColoredThreeGraph V where
  graph := G.graph
  partA := G.partB
  partB := G.partA
  disjoint_parts := G.disjoint_parts.symm
  mem_parts v := (G.mem_parts v).symm

/-- Definitional unfolding of `G.swapColors`. -/
lemma swapColors_def (G : TwoColoredThreeGraph V) :
    G.swapColors = ⟨G.graph, G.partB, G.partA, G.disjoint_parts.symm,
      fun v ↦ (G.mem_parts v).symm⟩ := by rfl

/-- Color swapping preserves the underlying `3`-graph. -/
@[simp, grind =] lemma swapColors_graph (G : TwoColoredThreeGraph V) :
    G.swapColors.graph = G.graph := by rfl

/-- The first color class of `G.swapColors` is `G.partB`. -/
@[simp, grind =] lemma swapColors_partA (G : TwoColoredThreeGraph V) :
    G.swapColors.partA = G.partB := by rfl

/-- The second color class of `G.swapColors` is `G.partA`. -/
@[simp, grind =] lemma swapColors_partB (G : TwoColoredThreeGraph V) :
    G.swapColors.partB = G.partA := by rfl

/-- Swapping colors twice recovers the original two-colored `3`-graph. -/
@[simp, grind =] lemma swapColors_swapColors (G : TwoColoredThreeGraph V) :
    G.swapColors.swapColors = G := by rfl

end TwoColoredThreeGraph

/-- The **complete odd-bipartite `3`-graph** `\mathsf{O}(A, B)` consisting of all `3`-element
subsets `e ⊆ A ∪ B` meeting `B` in an odd number of vertices. -/
def oddTriples {V : Type*} [DecidableEq V] (A B : Finset V) :
    TauCeti.UniformHypergraph 3 V where
  edges := ((A ∪ B).powersetCard 3).filter (fun e ↦ Odd #(e ∩ B))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `oddTriples A B`. -/
lemma oddTriples_def {V : Type*} [DecidableEq V] (A B : Finset V) :
    oddTriples A B = ⟨((A ∪ B).powersetCard 3).filter (fun e ↦ Odd #(e ∩ B)),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Hyperedge set of `oddTriples A B`. -/
lemma edges_oddTriples {V : Type*} [DecidableEq V] (A B : Finset V) :
    (oddTriples A B).edges = ((A ∪ B).powersetCard 3).filter (fun e ↦ Odd #(e ∩ B)) := by rfl

/-- Membership characterization for `(oddTriples A B).edges`. -/
@[simp, grind =] lemma mem_oddTriples_edges_iff {V : Type*} [DecidableEq V] {A B e : Finset V} :
    e ∈ (oddTriples A B).edges ↔ e ⊆ A ∪ B ∧ #e = 3 ∧ Odd #(e ∩ B) := by
  rw [edges_oddTriples, mem_filter, mem_powersetCard, and_assoc]

/-- The **complete even-bipartite `3`-graph** `\mathsf{E}(A, B)` consisting of all `3`-element
subsets `e ⊆ A ∪ B` meeting `B` in an even number of vertices. -/
def evenTriples {V : Type*} [DecidableEq V] (A B : Finset V) :
    TauCeti.UniformHypergraph 3 V where
  edges := ((A ∪ B).powersetCard 3).filter (fun e ↦ Even #(e ∩ B))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `evenTriples A B`. -/
lemma evenTriples_def {V : Type*} [DecidableEq V] (A B : Finset V) :
    evenTriples A B = ⟨((A ∪ B).powersetCard 3).filter (fun e ↦ Even #(e ∩ B)),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Hyperedge set of `evenTriples A B`. -/
lemma edges_evenTriples {V : Type*} [DecidableEq V] (A B : Finset V) :
    (evenTriples A B).edges = ((A ∪ B).powersetCard 3).filter (fun e ↦ Even #(e ∩ B)) := by rfl

/-- Membership characterization for `(evenTriples A B).edges`. -/
@[simp, grind =] lemma mem_evenTriples_edges_iff {V : Type*} [DecidableEq V] {A B e : Finset V} :
    e ∈ (evenTriples A B).edges ↔ e ⊆ A ∪ B ∧ #e = 3 ∧ Even #(e ∩ B) := by
  rw [edges_evenTriples, mem_filter, mem_powersetCard, and_assoc]

private lemma card_inter_add_card_inter_of_subset_union {V : Type*} [DecidableEq V]
    {A B e : Finset V} (hAB : Disjoint A B) (he : e ⊆ A ∪ B) :
    #(e ∩ A) + #(e ∩ B) = #e := by
  have hdisj : Disjoint (e ∩ A) (e ∩ B) := hAB.mono inf_le_right inf_le_right
  rw [← card_union_of_disjoint hdisj, ← inter_union_distrib_left, inter_eq_left.mpr he]

/-- For disjoint vertex sets `A` and `B`, interchanging `A` and `B` sends `\mathsf{O}(B, A)` to
`\mathsf{E}(A, B)` because `#(e ∩ A) + #(e ∩ B) = 3` is odd. -/
theorem oddTriples_swap {V : Type*} [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) :
    oddTriples B A = evenTriples A B := by
  ext e
  rw [mem_oddTriples_edges_iff, mem_evenTriples_edges_iff, union_comm]
  refine and_congr_right fun hsub ↦ and_congr_right fun hcard ↦ ?_
  have hsum : #(e ∩ A) + #(e ∩ B) = 3 :=
    (card_inter_add_card_inter_of_subset_union hAB hsub).trans hcard
  rw [Nat.odd_iff, Nat.even_iff]; omega

/-- Symmetric counterpart of `oddTriples_swap`: `\mathsf{E}(B, A) = \mathsf{O}(A, B)` when `A` and
`B` are disjoint. -/
theorem evenTriples_swap {V : Type*} [DecidableEq V] {A B : Finset V} (hAB : Disjoint A B) :
    evenTriples B A = oddTriples A B :=
  (oddTriples_swap hAB.symm).symm

/-- On a two-colored `3`-graph `L`, the complement of `oddTriples L.partA L.partB` inside the
complete `3`-graph is `evenTriples L.partA L.partB`. -/
@[simp, grind =] theorem complete_sdiff_oddTriples_edges {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) :
    (TauCeti.UniformHypergraph.complete 3 V).edges \ (oddTriples L.partA L.partB).edges =
      (evenTriples L.partA L.partB).edges := by
  ext e
  simp only [mem_sdiff, TauCeti.UniformHypergraph.mem_edges_complete, mem_oddTriples_edges_iff,
    mem_evenTriples_edges_iff, L.partA_union_partB, subset_univ, true_and, not_and]
  exact ⟨fun ⟨h3, hn⟩ ↦ ⟨h3, Nat.not_odd_iff_even.mp (hn h3)⟩,
    fun ⟨h3, hev⟩ ↦ ⟨h3, fun _ ↦ Nat.not_odd_iff_even.mpr hev⟩⟩

/-- On a two-colored `3`-graph `L`, the complement of `evenTriples L.partA L.partB` inside the
complete `3`-graph is `oddTriples L.partA L.partB`. -/
@[simp, grind =] theorem complete_sdiff_evenTriples_edges {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) :
    (TauCeti.UniformHypergraph.complete 3 V).edges \ (evenTriples L.partA L.partB).edges =
      (oddTriples L.partA L.partB).edges := by
  ext e
  simp only [mem_sdiff, TauCeti.UniformHypergraph.mem_edges_complete, mem_evenTriples_edges_iff,
    mem_oddTriples_edges_iff, L.partA_union_partB, subset_univ, true_and, not_and]
  exact ⟨fun ⟨h3, hn⟩ ↦ ⟨h3, Nat.not_even_iff_odd.mp (hn h3)⟩,
    fun ⟨h3, hod⟩ ↦ ⟨h3, fun _ ↦ Nat.not_even_iff_odd.mpr hod⟩⟩

/-- A **color-preserving homomorphism** from `F` to `G` is a vertex map `φ : U → V` preserving
`partA`, preserving `partB`, and inducing a hypergraph homomorphism `F.graph.IsHom G.graph φ`. -/
def IsColorHom {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) (φ : U → V) : Prop :=
  (∀ u ∈ F.partA, φ u ∈ G.partA) ∧ (∀ u ∈ F.partB, φ u ∈ G.partB) ∧ F.graph.IsHom G.graph φ

/-- Definitional unfolding of `IsColorHom F G φ`. -/
lemma isColorHom_def {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) (φ : U → V) :
    IsColorHom F G φ =
      ((∀ u ∈ F.partA, φ u ∈ G.partA) ∧ (∀ u ∈ F.partB, φ u ∈ G.partB) ∧
        F.graph.IsHom G.graph φ) := by rfl

/-- Characterization of `IsColorHom F G φ`. -/
@[simp, grind =] lemma isColorHom_iff {U V : Type*} [DecidableEq V] {F : TwoColoredThreeGraph U}
    {G : TwoColoredThreeGraph V} {φ : U → V} :
    IsColorHom F G φ ↔
      (∀ u ∈ F.partA, φ u ∈ G.partA) ∧ (∀ u ∈ F.partB, φ u ∈ G.partB) ∧
        F.graph.IsHom G.graph φ := Iff.rfl

/-- Decidability of `IsColorHom F G`. -/
instance instDecidablePredIsColorHom {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) : DecidablePred (IsColorHom F G) :=
  fun _ ↦ decidable_of_iff' _ isColorHom_iff

/-- An **injective color-preserving homomorphism** (labeled color-preserving copy) of `F` in `G`. -/
def IsColorEmbed {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) (φ : U → V) : Prop :=
  Function.Injective φ ∧ IsColorHom F G φ

/-- Definitional unfolding of `IsColorEmbed F G φ`. -/
lemma isColorEmbed_def {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) (φ : U → V) :
    IsColorEmbed F G φ = (Function.Injective φ ∧ IsColorHom F G φ) := by rfl

/-- Characterization of `IsColorEmbed F G φ`. -/
@[simp, grind =] lemma isColorEmbed_iff {U V : Type*} [DecidableEq V] {F : TwoColoredThreeGraph U}
    {G : TwoColoredThreeGraph V} {φ : U → V} :
    IsColorEmbed F G φ ↔ Function.Injective φ ∧ IsColorHom F G φ := Iff.rfl

/-- Decidability of `IsColorEmbed F G`. -/
instance instDecidablePredIsColorEmbed {U V : Type*} [Fintype U] [DecidableEq V]
    (F : TwoColoredThreeGraph U) (G : TwoColoredThreeGraph V) :
    DecidablePred (IsColorEmbed F G) := by
  classical exact fun _ ↦ decidable_of_iff' _ isColorEmbed_iff

/-- A two-colored `3`-graph `G` is **`F`-free** if no injective color-preserving homomorphism from
`F` into `G` exists. -/
def IsColorFree {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) : Prop :=
  ¬ ∃ φ : U → V, IsColorEmbed F G φ

/-- Definitional unfolding of `IsColorFree F G`. -/
lemma isColorFree_def {U V : Type*} [DecidableEq V] (F : TwoColoredThreeGraph U)
    (G : TwoColoredThreeGraph V) :
    IsColorFree F G = ¬ ∃ φ : U → V, IsColorEmbed F G φ := by rfl

/-- Characterization of `IsColorFree F G`. -/
@[simp, grind =] lemma isColorFree_iff {U V : Type*} [DecidableEq V] {F : TwoColoredThreeGraph U}
    {G : TwoColoredThreeGraph V} :
    IsColorFree F G ↔ ¬ ∃ φ : U → V, IsColorEmbed F G φ := Iff.rfl

/-- The number of **labeled color-preserving copies** (injective color-preserving homomorphisms) of
`F` in `G`. -/
noncomputable def colorCopyCount {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : TwoColoredThreeGraph U) (G : TwoColoredThreeGraph V) : ℕ :=
  #(Finset.univ.filter fun φ : U ↪ V ↦ IsColorHom F G φ)

/-- Definitional unfolding of `colorCopyCount F G`. -/
lemma colorCopyCount_def {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (F : TwoColoredThreeGraph U) (G : TwoColoredThreeGraph V) :
    colorCopyCount F G = #(Finset.univ.filter fun φ : U ↪ V ↦ IsColorHom F G φ) := by rfl

/-- Filtering vertex maps `U → V` by `IsColorEmbed F G` counts `colorCopyCount F G`. -/
lemma card_filter_isColorEmbed_eq_colorCopyCount {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (F : TwoColoredThreeGraph U) (G : TwoColoredThreeGraph V) :
    #(Finset.univ.filter fun φ : U → V ↦ IsColorEmbed F G φ) = colorCopyCount F G := by
  rw [colorCopyCount_def]
  refine card_bij (fun φ hφ ↦ ⟨φ, (mem_filter.mp hφ).2.1⟩)
    (fun φ hφ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hφ).2.2⟩)
    (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
    (fun ψ hψ ↦ ⟨ψ, mem_filter.mpr ⟨mem_univ _, ψ.injective, (mem_filter.mp hψ).2⟩, rfl⟩)

/-- Color swapping on both domain and codomain preserves `IsColorHom`. -/
lemma isColorHom_swapColors_iff {U V : Type*} [DecidableEq V] {F : TwoColoredThreeGraph U}
    {G : TwoColoredThreeGraph V} {φ : U → V} :
    IsColorHom F.swapColors G.swapColors φ ↔ IsColorHom F G φ := by
  simp [isColorHom_iff, and_left_comm]

/-! ### 2. Forbidden configurations `\mathcal{P}` and `\mathcal{J}` -/

private def baseGraphP : TauCeti.UniformHypergraph 3 (Fin 5) where
  edges := {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}}
  edge_card := by decide

/-- The `5`-vertex two-colored `3`-graph `P_1` with hyperedges `{{0,1,2}, {0,1,3}, {0,2,4}}`,
`partA = {0, 1, 2, 3}`, and `partB = {4}`. -/
def configP1 : TwoColoredThreeGraph (Fin 5) where
  graph := baseGraphP
  partA := {0, 1, 2, 3}
  partB := {4}
  disjoint_parts := by decide
  mem_parts := by decide

@[simp] lemma configP1_edges : configP1.graph.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}} := by rfl
@[simp] lemma configP1_partA : configP1.partA = {0, 1, 2, 3} := by rfl
@[simp] lemma configP1_partB : configP1.partB = {4} := by rfl

/-- The `5`-vertex two-colored `3`-graph `P_2` with hyperedges `{{0,1,2}, {0,1,3}, {0,2,4}}`,
`partA = {2, 3, 4}`, and `partB = {0, 1}`. -/
def configP2 : TwoColoredThreeGraph (Fin 5) where
  graph := baseGraphP
  partA := {2, 3, 4}
  partB := {0, 1}
  disjoint_parts := by decide
  mem_parts := by decide

@[simp] lemma configP2_edges : configP2.graph.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}} := by rfl
@[simp] lemma configP2_partA : configP2.partA = {2, 3, 4} := by rfl
@[simp] lemma configP2_partB : configP2.partB = {0, 1} := by rfl

/-- The color-swapped `5`-vertex configuration `P_1^{\mathrm{sw}}`. -/
def configP1Sw : TwoColoredThreeGraph (Fin 5) := configP1.swapColors
@[simp] lemma configP1Sw_eq : configP1Sw = configP1.swapColors := by rfl

/-- The color-swapped `5`-vertex configuration `P_2^{\mathrm{sw}}`. -/
def configP2Sw : TwoColoredThreeGraph (Fin 5) := configP2.swapColors
@[simp] lemma configP2Sw_eq : configP2Sw = configP2.swapColors := by rfl

/-- Enumeration `0 ↦ P_1`, `1 ↦ P_2`, `2 ↦ P_1^{\mathrm{sw}}`, `3 ↦ P_2^{\mathrm{sw}}` of the
four forbidden `5`-vertex configurations `\mathcal{P}`. -/
def configP : Fin 4 → TwoColoredThreeGraph (Fin 5)
  | 0 => configP1
  | 1 => configP2
  | 2 => configP1Sw
  | 3 => configP2Sw

@[simp] lemma configP_zero : configP 0 = configP1 := by rfl
@[simp] lemma configP_one : configP 1 = configP2 := by rfl
@[simp] lemma configP_two : configP 2 = configP1Sw := by rfl
@[simp] lemma configP_three : configP 3 = configP2Sw := by rfl

/-- The `4`-vertex two-colored `3`-graph `J_1` with hyperedges `{{0,1,2}, {0,1,3}}`,
`partA = {0, 1, 2}`, and `partB = {3}`. -/
def configJ1 : TwoColoredThreeGraph (Fin 4) where
  graph := ⟨{{0, 1, 2}, {0, 1, 3}}, by decide⟩
  partA := {0, 1, 2}
  partB := {3}
  disjoint_parts := by decide
  mem_parts := by decide

@[simp] lemma configJ1_edges : configJ1.graph.edges = {{0, 1, 2}, {0, 1, 3}} := by rfl
@[simp] lemma configJ1_partA : configJ1.partA = {0, 1, 2} := by rfl
@[simp] lemma configJ1_partB : configJ1.partB = {3} := by rfl

/-- The `4`-vertex two-colored `3`-graph `J_2` with hyperedges `{{0,1,2}, {0,2,3}}`,
`partA = {0, 1}`, and `partB = {2, 3}`. -/
def configJ2 : TwoColoredThreeGraph (Fin 4) where
  graph := ⟨{{0, 1, 2}, {0, 2, 3}}, by decide⟩
  partA := {0, 1}
  partB := {2, 3}
  disjoint_parts := by decide
  mem_parts := by decide

@[simp] lemma configJ2_edges : configJ2.graph.edges = {{0, 1, 2}, {0, 2, 3}} := by rfl
@[simp] lemma configJ2_partA : configJ2.partA = {0, 1} := by rfl
@[simp] lemma configJ2_partB : configJ2.partB = {2, 3} := by rfl

/-- The color-swapped `4`-vertex configuration `J_1^{\mathrm{sw}}`. -/
def configJ1Sw : TwoColoredThreeGraph (Fin 4) := configJ1.swapColors
@[simp] lemma configJ1Sw_eq : configJ1Sw = configJ1.swapColors := by rfl

/-- The color-swapped `4`-vertex configuration `J_2^{\mathrm{sw}}`. -/
def configJ2Sw : TwoColoredThreeGraph (Fin 4) := configJ2.swapColors
@[simp] lemma configJ2Sw_eq : configJ2Sw = configJ2.swapColors := by rfl

/-- Enumeration `0 ↦ J_1`, `1 ↦ J_2`, `2 ↦ J_1^{\mathrm{sw}}`, `3 ↦ J_2^{\mathrm{sw}}` of the
four `4`-vertex configurations `\mathcal{J}`. -/
def configJ : Fin 4 → TwoColoredThreeGraph (Fin 4)
  | 0 => configJ1
  | 1 => configJ2
  | 2 => configJ1Sw
  | 3 => configJ2Sw

@[simp] lemma configJ_zero : configJ 0 = configJ1 := by rfl
@[simp] lemma configJ_one : configJ 1 = configJ2 := by rfl
@[simp] lemma configJ_two : configJ 2 = configJ1Sw := by rfl
@[simp] lemma configJ_three : configJ 3 = configJ2Sw := by rfl

/-- Every configuration `configP i` admits a color-preserving homomorphism to `configJ i` whose
fibers each have cardinality at most `2`. -/
theorem exists_colorHom_configP_configJ :
    ∀ i : Fin 4, ∃ φ : Fin 5 → Fin 4,
      IsColorHom (configP i) (configJ i) φ ∧ ∀ y : Fin 4, #(Finset.univ.filter (φ · = y)) ≤ 2 := by
  intro i
  fin_cases i
  · exact ⟨![0, 2, 1, 1, 3], by decide⟩
  · exact ⟨![2, 3, 0, 0, 1], by decide⟩
  · exact ⟨![0, 2, 1, 1, 3], by decide⟩
  · exact ⟨![2, 3, 0, 0, 1], by decide⟩

/-! ### 3. Pair-link decomposition and `\mathcal{J}`-freeness characterization -/

/-- The `partA`-link `N_A(p) = {w ∈ L.partA | insert w p ∈ L.graph.edges}` of `p`. -/
def linkA {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) : Finset V :=
  L.partA.filter fun w ↦ insert w p ∈ L.graph.edges

/-- Definitional unfolding of `linkA L p`. -/
lemma linkA_def {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkA L p = L.partA.filter fun w ↦ insert w p ∈ L.graph.edges := by rfl

/-- The `partB`-link `N_B(p) = {w ∈ L.partB | insert w p ∈ L.graph.edges}` of `p`. -/
def linkB {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) : Finset V :=
  L.partB.filter fun w ↦ insert w p ∈ L.graph.edges

/-- Definitional unfolding of `linkB L p`. -/
lemma linkB_def {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkB L p = L.partB.filter fun w ↦ insert w p ∈ L.graph.edges := by rfl

/-- The full link `N_L(p) = {w ∈ L.partA ∪ L.partB | insert w p ∈ L.graph.edges}` of `p`. -/
def linkAll {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) : Finset V :=
  (L.partA ∪ L.partB).filter fun w ↦ insert w p ∈ L.graph.edges

/-- Definitional unfolding of `linkAll L p`. -/
lemma linkAll_def {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkAll L p = (L.partA ∪ L.partB).filter fun w ↦ insert w p ∈ L.graph.edges := by rfl

@[simp, grind =] lemma mem_linkA_iff {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {p : Finset V} {w : V} : w ∈ linkA L p ↔ w ∈ L.partA ∧ insert w p ∈ L.graph.edges :=
  mem_filter

@[simp, grind =] lemma mem_linkB_iff {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {p : Finset V} {w : V} : w ∈ linkB L p ↔ w ∈ L.partB ∧ insert w p ∈ L.graph.edges :=
  mem_filter

@[simp, grind =] lemma mem_linkAll_iff {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {p : Finset V} {w : V} : w ∈ linkAll L p ↔ insert w p ∈ L.graph.edges := by
  rw [linkAll_def, mem_filter, mem_union, and_iff_right (L.mem_parts w)]

/-- Every vertex in `linkA L p` belongs to `L.partA`. -/
lemma linkA_subset_partA {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkA L p ⊆ L.partA :=
  filter_subset _ _

/-- Every vertex in `linkB L p` belongs to `L.partB`. -/
lemma linkB_subset_partB {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkB L p ⊆ L.partB :=
  filter_subset _ _

@[simp] lemma linkA_swapColors {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    (p : Finset V) : linkA L.swapColors p = linkB L p := by rfl

@[simp] lemma linkB_swapColors {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    (p : Finset V) : linkB L.swapColors p = linkA L p := by rfl

private lemma notMem_of_insert_mem_edges {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {p : Finset V} {w : V} (hp : #p = 2)
    (he : insert w p ∈ H.edges) : w ∉ p := by
  intro hwp
  have hcard := H.edge_card (insert w p) he
  rw [insert_eq_of_mem hwp, hp] at hcard
  omega

/-- The full link `linkAll L p` decomposes into `linkA L p ∪ linkB L p`. -/
lemma linkAll_eq_union {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    linkAll L p = linkA L p ∪ linkB L p := by
  ext w; simp [linkAll_def, linkA_def, linkB_def, or_and_right]

/-- The two color-restricted links `linkA L p` and `linkB L p` are disjoint. -/
lemma disjoint_linkA_linkB {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    (p : Finset V) : Disjoint (linkA L p) (linkB L p) :=
  L.disjoint_parts.mono (linkA_subset_partA L p) (linkB_subset_partB L p)

/-- The cardinality of `linkAll L p` is `#(linkA L p) + #(linkB L p)`. -/
lemma card_linkAll_eq_add {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    (p : Finset V) : #(linkAll L p) = #(linkA L p) + #(linkB L p) := by
  rw [linkAll_eq_union, card_union_of_disjoint (disjoint_linkA_linkB L p)]

/-- For any `2`-element vertex subset `p`, `#(linkAll L p)` equals `L.graph.codegree p`. -/
lemma card_linkAll_eq_codegree {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    {p : Finset V} (hp : #p = 2) : #(linkAll L p) = L.graph.codegree p := by
  rw [TauCeti.UniformHypergraph.codegree_def]
  refine card_bij (fun w _ ↦ insert w p) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨mem_linkAll_iff.mp hw, subset_insert w p⟩
  · intro w₁ hw₁ w₂ _ hEq
    have hw₁p : w₁ ∉ p := notMem_of_insert_mem_edges hp (mem_linkAll_iff.mp hw₁)
    have hmem : w₁ ∈ insert w₂ p := hEq ▸ mem_insert_self w₁ p
    exact (mem_insert.mp hmem).resolve_right hw₁p
  · intro e he
    rcases mem_filter.mp he with ⟨heL, hpe⟩
    have hdiff : #(e \ p) = 1 := by
      rw [card_sdiff_of_subset hpe, L.graph.edge_card e heL, hp]
    rcases card_eq_one.mp hdiff with ⟨w, hw⟩
    have heq : insert w p = e := by
      calc insert w p = {w} ∪ p := by ext x; simp
        _ = (e \ p) ∪ p := by rw [hw]
        _ = e := sdiff_union_of_subset hpe
    exact ⟨w, mem_linkAll_iff.mpr (heq ▸ heL), heq⟩

private lemma fin4_injective_of_pairwise_ne {V : Type*} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    Function.Injective ![v₀, v₁, v₂, v₃] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Any pair `{x, y}` (`x ≠ y`) with `a ∈ linkA L {x, y}` and `b ∈ linkB L {x, y}` yields an
explicit labeled color-preserving copy of `configJ 0`, `configJ 1`, `configJ 2`, or `configJ 3`
according to the colors of `x` and `y`. -/
lemma isColorEmbed_of_linkA_linkB {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    {x y a b : V} (hxy : x ≠ y) (ha : a ∈ linkA L {x, y}) (hb : b ∈ linkB L {x, y}) :
    (x ∈ L.partA ∧ y ∈ L.partA → IsColorEmbed (configJ 0) L ![x, y, a, b]) ∧
      (x ∈ L.partA ∧ y ∈ L.partB → IsColorEmbed (configJ 1) L ![x, a, y, b]) ∧
      (x ∈ L.partB ∧ y ∈ L.partB → IsColorEmbed (configJ 2) L ![x, y, b, a]) ∧
      (x ∈ L.partB ∧ y ∈ L.partA → IsColorEmbed (configJ 3) L ![x, b, y, a]) := by
  rcases mem_linkA_iff.mp ha with ⟨haA, haE⟩
  rcases mem_linkB_iff.mp hb with ⟨hbB, hbE⟩
  have hp2 : #({x, y} : Finset V) = 2 := card_pair hxy
  have hap : a ∉ ({x, y} : Finset V) := notMem_of_insert_mem_edges hp2 haE
  have hbp : b ∉ ({x, y} : Finset V) := notMem_of_insert_mem_edges hp2 hbE
  have hax : x ≠ a := fun h ↦ hap (by simp [h])
  have hay : y ≠ a := fun h ↦ hap (by simp [h])
  have hbx : x ≠ b := fun h ↦ hbp (by simp [h])
  have hby : y ≠ b := fun h ↦ hbp (by simp [h])
  have hab : a ≠ b := fun h ↦ L.not_mem_partB_of_mem_partA haA (h ▸ hbB)
  have he_xya : ({x, y, a} : Finset V) ∈ L.graph.edges := by
    convert haE using 1; ext z; simp [or_comm, or_left_comm]
  have he_xyb : ({x, y, b} : Finset V) ∈ L.graph.edges := by
    convert hbE using 1; ext z; simp [or_comm, or_left_comm]
  have he_xay : ({x, a, y} : Finset V) ∈ L.graph.edges := by
    convert haE using 1; ext z; simp [or_comm, or_left_comm]
  have he_xby : ({x, b, y} : Finset V) ∈ L.graph.edges := by
    convert hbE using 1; ext z; simp [or_comm, or_left_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hxA, hyA⟩
    refine ⟨fin4_injective_of_pairwise_ne hxy hax hbx hay hby hab, ?_, ?_, ?_⟩
    · intro u hu; fin_cases u <;> simp_all
    · intro u hu; fin_cases u <;> simp_all
    · rw [TauCeti.UniformHypergraph.isHom_iff]
      intro e he
      simp only [configJ_zero, configJ1_edges, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [image_insert, image_singleton] using he_xya
      · simpa [image_insert, image_singleton] using he_xyb
  · rintro ⟨hxA, hyB⟩
    refine ⟨fin4_injective_of_pairwise_ne hax hxy hbx hay.symm hab hby, ?_, ?_, ?_⟩
    · intro u hu; fin_cases u <;> simp_all
    · intro u hu; fin_cases u <;> simp_all
    · rw [TauCeti.UniformHypergraph.isHom_iff]
      intro e he
      simp only [configJ_one, configJ2_edges, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [image_insert, image_singleton] using he_xay
      · simpa [image_insert, image_singleton] using he_xyb
  · rintro ⟨hxB, hyB⟩
    refine ⟨fin4_injective_of_pairwise_ne hxy hbx hax hby hay hab.symm, ?_, ?_, ?_⟩
    · intro u hu; fin_cases u <;> simp_all
    · intro u hu; fin_cases u <;> simp_all
    · rw [TauCeti.UniformHypergraph.isHom_iff]
      intro e he
      simp only [configJ_two, configJ1Sw_eq, TwoColoredThreeGraph.swapColors_graph, configJ1_edges,
        mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [image_insert, image_singleton] using he_xyb
      · simpa [image_insert, image_singleton] using he_xya
  · rintro ⟨hxB, hyA⟩
    refine ⟨fin4_injective_of_pairwise_ne hbx hxy hax hby.symm hab.symm hay, ?_, ?_, ?_⟩
    · intro u hu; fin_cases u <;> simp_all
    · intro u hu; fin_cases u <;> simp_all
    · rw [TauCeti.UniformHypergraph.isHom_iff]
      intro e he
      simp only [configJ_three, configJ2Sw_eq, TwoColoredThreeGraph.swapColors_graph,
        configJ2_edges, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [image_insert, image_singleton] using he_xby
      · simpa [image_insert, image_singleton] using he_xya

/-- Exact characterization of `\mathcal{J}`-freeness: `L` avoids all four configurations `configJ i`
if and only if every `2`-element vertex subset has its link contained in a single color class. -/
theorem jFree_iff_linkA_or_linkB_eq_empty {V : Type*} [DecidableEq V]
    (L : TwoColoredThreeGraph V) :
    (∀ i : Fin 4, IsColorFree (configJ i) L) ↔
      ∀ p : Finset V, #p = 2 → linkA L p = ∅ ∨ linkB L p = ∅ := by
  constructor
  · intro hfree p hp
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rcases card_eq_two.mp hp with ⟨x, y, hxy, rfl⟩
    have hem := isColorEmbed_of_linkA_linkB L hxy ha hb
    rcases L.mem_parts x with hxA | hxB <;> rcases L.mem_parts y with hyA | hyB
    · exact hfree 0 ⟨_, hem.1 ⟨hxA, hyA⟩⟩
    · exact hfree 1 ⟨_, hem.2.1 ⟨hxA, hyB⟩⟩
    · exact hfree 3 ⟨_, hem.2.2.2 ⟨hxB, hyA⟩⟩
    · exact hfree 2 ⟨_, hem.2.2.1 ⟨hxB, hyB⟩⟩
  · intro hlink i ⟨φ, hinj, hA, hB, hhom⟩
    rw [TauCeti.UniformHypergraph.isHom_iff] at hhom
    have himg : ∀ u v w : Fin 4, ({u, v, w} : Finset (Fin 4)) ∈ (configJ i).graph.edges →
        insert (φ w) {φ u, φ v} ∈ L.graph.edges := by
      intro u v w he
      have h := hhom _ he
      convert h using 1
      ext z; simp [or_comm, or_left_comm]
    fin_cases i
    · have hp : #({φ 0, φ 1} : Finset V) = 2 := card_pair (hinj.ne (by decide))
      have ha : φ 2 ∈ linkA L {φ 0, φ 1} :=
        mem_linkA_iff.mpr ⟨hA 2 (by decide), himg 0 1 2 (by decide)⟩
      have hb : φ 3 ∈ linkB L {φ 0, φ 1} :=
        mem_linkB_iff.mpr ⟨hB 3 (by decide), himg 0 1 3 (by decide)⟩
      rcases hlink _ hp with h0 | h0 <;> simp [h0] at ha hb
    · have hp : #({φ 0, φ 2} : Finset V) = 2 := card_pair (hinj.ne (by decide))
      have ha : φ 1 ∈ linkA L {φ 0, φ 2} := by
        refine mem_linkA_iff.mpr ⟨hA 1 (by decide), ?_⟩
        have h := hhom {0, 1, 2} (by decide)
        convert h using 1; ext z; simp [or_left_comm]
      have hb : φ 3 ∈ linkB L {φ 0, φ 2} :=
        mem_linkB_iff.mpr ⟨hB 3 (by decide), himg 0 2 3 (by decide)⟩
      rcases hlink _ hp with h0 | h0 <;> simp [h0] at ha hb
    · have hp : #({φ 0, φ 1} : Finset V) = 2 := card_pair (hinj.ne (by decide))
      have ha : φ 3 ∈ linkA L {φ 0, φ 1} :=
        mem_linkA_iff.mpr ⟨hA 3 (by decide), himg 0 1 3 (by decide)⟩
      have hb : φ 2 ∈ linkB L {φ 0, φ 1} :=
        mem_linkB_iff.mpr ⟨hB 2 (by decide), himg 0 1 2 (by decide)⟩
      rcases hlink _ hp with h0 | h0 <;> simp [h0] at ha hb
    · have hp : #({φ 0, φ 2} : Finset V) = 2 := card_pair (hinj.ne (by decide))
      have ha : φ 3 ∈ linkA L {φ 0, φ 2} :=
        mem_linkA_iff.mpr ⟨hA 3 (by decide), himg 0 2 3 (by decide)⟩
      have hb : φ 1 ∈ linkB L {φ 0, φ 2} := by
        refine mem_linkB_iff.mpr ⟨hB 1 (by decide), ?_⟩
        have h := hhom {0, 1, 2} (by decide)
        convert h using 1; ext z; simp [or_left_comm]
      rcases hlink _ hp with h0 | h0 <;> simp [h0] at ha hb

/-- Swapping vertex colors preserves freeness from the `\mathcal{J}` family. -/
lemma isColorFree_swapColors_configJ {V : Type*} [DecidableEq V]
    {L : TwoColoredThreeGraph V} (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L) :
    ∀ i : Fin 4, IsColorFree (configJ i) L.swapColors := by
  intro i ⟨φ, hinj, hhom⟩
  have hhom' : IsColorHom (configJ i).swapColors L φ := by
    have := isColorHom_swapColors_iff (F := (configJ i).swapColors) (G := L) (φ := φ)
    rw [TwoColoredThreeGraph.swapColors_swapColors] at this
    exact this.mp hhom
  fin_cases i
  · exact hfree 2 ⟨φ, hinj, hhom'⟩
  · exact hfree 3 ⟨φ, hinj, hhom'⟩
  · exact hfree 0 ⟨φ, hinj, hhom'⟩
  · exact hfree 1 ⟨φ, hinj, hhom'⟩

end Papers.arxiv_2606_22828
