module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth, "NOC NOC,
   who's there? Clustering systems of tree-child and normal networks", arXiv:2609.13336,
   https://arxiv.org/abs/2609.13336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna Lindeberg, Marc Hellmuth,
"NOC NOC, who's there? Clustering systems of tree-child and normal networks",
arXiv:2609.13336 (v1), https://arxiv.org/abs/2609.13336.
Original paper copyright (c) 2026 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.13336/README.md.
-/

public import Papers.arxiv_2609_13336.Network
public import Papers.arxiv_2609_13336.SetSystemBounds

/-!
# Hasse Realizations and the NOC Characterization of Normal Networks (`arXiv:2609.13336`)

This module formalizes the bridge between phylogenetic networks and clustering systems from
Sections 2, 3, 4, and 5 of Anna Lindeberg and Marc Hellmuth, *"NOC NOC, who's there? Clustering
systems of tree-child and normal networks"* (`arXiv:2609.13336v1`):

1. **Clustering systems of networks**: `isClusteringSystem_clusteringSystem` (Hellmuth et al. 2023,
   Lemma 14).
2. **Visibility vs. inclusion-visibility (Lemma 2)**:
   `IsVisibleWitness.isInclusionVisibleWitness_cluster`, `IsVisible.isInclusionVisible_cluster`,
   `IsSemiRegular.isVisibleWitness_of_isInclusionVisibleWitness`, and
   `IsSemiRegular.isVisible_iff_isInclusionVisible_cluster`.
3. **Characterization of normal networks (Theorem 5)**:
   `isNormal_iff_isSemiRegular_and_forall_isInclusionVisible`,
   `isNormal_iff_isSemiRegular_and_hasNOCProperty`, and `tfae_isNormal`.
4. **Cover digraph and Hasse network $\mathcal{H}(\mathfrak{C})$**: `hasseDigraph`,
   `hasseDigraph_adj_iff_covBy`, `hasseNetwork`, `IsRegular`, uniqueness of regular realizations,
   and `isRegular_iff_isSemiRegular_and_isStrongPhylogenetic` /
   `IsNormal.isRegular_iff_isStrongPhylogenetic` (Hellmuth et al. 2023, Theorem 2 & Proposition 2;
   Hellmuth, Lindeberg, and Moulton 2026, Theorem 3.14).
5. **Realizability characterization (Corollary 6)**: `isNormal_hasseNetwork_of_hasNOCProperty`,
   `hasNOCProperty_iff_exists_isNormal_realizes`,
   `hasNOCProperty_iff_exists_isTreeChild_realizes`, and `tfae_clusteringSystem_noc`.
6. **Sharp quadratic cluster and vertex bounds (Corollary 7)** and hereditary normal realizability
   (Section 5).

## Main declarations

* `PhylogeneticNetwork.isClusteringSystem_clusteringSystem`
* `PhylogeneticNetwork.IsVisible.isInclusionVisible_cluster`,
  `PhylogeneticNetwork.IsSemiRegular.isVisible_iff_isInclusionVisible_cluster`
* `PhylogeneticNetwork.isNormal_iff_isSemiRegular_and_forall_isInclusionVisible`,
  `PhylogeneticNetwork.isNormal_iff_isSemiRegular_and_hasNOCProperty`,
  `PhylogeneticNetwork.tfae_isNormal`
* `PhylogeneticNetwork.hasseDigraph`, `PhylogeneticNetwork.hasseDigraph_adj_iff_covBy`,
  `PhylogeneticNetwork.hasseNetwork`, `PhylogeneticNetwork.IsRegular`,
  `PhylogeneticNetwork.isRegular_iff_isSemiRegular_and_isStrongPhylogenetic`,
  `PhylogeneticNetwork.IsNormal.isRegular_iff_isStrongPhylogenetic`
* `PhylogeneticNetwork.isNormal_hasseNetwork_of_hasNOCProperty`,
  `PhylogeneticNetwork.tfae_clusteringSystem_noc`
* `PhylogeneticNetwork.IsTreeChild.card_clusteringSystem_le`,
  `PhylogeneticNetwork.IsNormal.card_clusteringSystem_le`,
  `PhylogeneticNetwork.IsTreeChild.card_vertex_le_of_isRegular`,
  `PhylogeneticNetwork.IsNormal.card_vertex_le_of_isRegular`,
  `PhylogeneticNetwork.exists_isNormal_isRegular_card_clusteringSystem_and_vertex_eq`
* `PhylogeneticNetwork.exists_isNormal_realizes_of_subset`

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 2 (lines 203, 213–233): `isClusteringSystem_clusteringSystem`, `hasseDigraph`,
  `hasseNetwork`, `hasseOfNetwork`, `IsRegular`, `IsRegular.iso_hasseNetwork`,
  `IsRegular.iso_of_clusteringSystem_eq`, `isRegular_iff_isSemiRegular_and_isStrongPhylogenetic`.
* Section 3 (Lemma 2, lines 267–299):
  `IsVisibleWitness.isInclusionVisibleWitness_cluster`, `IsVisible.isInclusionVisible_cluster`,
  `IsSemiRegular.isVisibleWitness_of_isInclusionVisibleWitness`,
  `IsSemiRegular.isVisible_iff_isInclusionVisible_cluster`.
* Section 4 (Theorem 5, lines 379–397):
  `isNormal_iff_isSemiRegular_and_forall_isInclusionVisible`,
  `isNormal_iff_isSemiRegular_and_hasNOCProperty`, `tfae_isNormal`.
* Section 4 (Corollary 6, lines 406–433):
  `isNormal_hasseNetwork_of_forall_isInclusionVisible`, `isNormal_hasseNetwork_of_hasNOCProperty`,
  `IsTreeChild.hasNOCProperty_clusteringSystem`, `IsNormal.hasNOCProperty_clusteringSystem`,
  `hasNOCProperty_iff_exists_isNormal_realizes`, `hasNOCProperty_iff_exists_isTreeChild_realizes`,
  `tfae_clusteringSystem_noc`.
* Section 4 (Corollary 7, lines 445–463): `IsTreeChild.card_clusteringSystem_le`,
  `IsNormal.card_clusteringSystem_le`, `IsTreeChild.card_vertex_le_of_isRegular`,
  `IsNormal.card_vertex_le_of_isRegular`,
  `exists_isNormal_isRegular_card_clusteringSystem_and_vertex_eq`.
* Section 4 (lines 533–541): `IsNormal.isRegular_iff_isStrongPhylogenetic`.
* Section 5 (lines 599–603): `exists_isNormal_realizes_of_subset`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

namespace PhylogeneticNetwork

/-! ### 1. Clustering systems of networks and visibility correspondence -/

section VisibilityCorrespondence

variable {X : Type u} [Fintype X]

/-- The cluster family `N.clusteringSystem` of any phylogenetic network `N` on `X` is a
clustering system. -/
theorem isClusteringSystem_clusteringSystem (N : PhylogeneticNetwork X) :
    IsClusteringSystem N.clusteringSystem :=
  ⟨N.univ_mem_clusteringSystem, N.empty_notMem_clusteringSystem,
    N.singleton_mem_clusteringSystem⟩

/-- If `x` is a visibility witness for vertex `v` in `N`, then `x` is an inclusion-visible
witness for `N.cluster v` in `N.clusteringSystem`. -/
theorem IsVisibleWitness.isInclusionVisibleWitness_cluster {N : PhylogeneticNetwork X}
    {v : N.V} {x : X} (h : N.IsVisibleWitness v x) :
    IsInclusionVisibleWitness N.clusteringSystem (N.cluster v) x := by
  refine ⟨h.mem_cluster, fun D hD hxD ↦ ?_⟩
  obtain ⟨w, rfl⟩ := mem_clusteringSystem.mp hD
  have hxw : N.ReachLe (N.leaf x) w := PhylogeneticNetwork.mem_cluster.mp hxD
  obtain ⟨p₁⟩ := reachLe_iff_nonempty_arrowWalk.mp (N.reachLe_root w)
  obtain ⟨p₂⟩ := reachLe_iff_nonempty_arrowWalk.mp hxw
  have hv : v ∈ (p₁.comp p₂).vertices := h.mem_vertices (p₁.comp p₂)
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hv
  rcases hv with hv₁ | hv₂
  · have hv₁' : v ∈ p₁.vertices := List.dropLast_subset _ hv₁
    obtain ⟨_, q, -⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ N.root w p₁ v hv₁'
    exact .inl (cluster_mono (reachLe_iff_nonempty_arrowWalk.mpr ⟨q⟩))
  · obtain ⟨q, _, -⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ w (N.leaf x) p₂ v hv₂
    exact .inr (cluster_mono (reachLe_iff_nonempty_arrowWalk.mpr ⟨q⟩))

/-- If vertex `v` is visible in `N`, then `N.cluster v` is inclusion-visible in
`N.clusteringSystem`. -/
theorem IsVisible.isInclusionVisible_cluster {N : PhylogeneticNetwork X} {v : N.V}
    (h : N.IsVisible v) : IsInclusionVisible N.clusteringSystem (N.cluster v) :=
  let ⟨x, hx⟩ := h
  ⟨x, hx.isInclusionVisibleWitness_cluster⟩

private lemma mem_vertices_of_reachLe_of_forall_areComparable {N : PhylogeneticNetwork X}
    (hN : N.IsSemiRegular) {v : N.V} :
    ∀ {u t : N.V} (q : TauCeti.ArrowWalk N.digraph.AdjHom u t),
      N.ReachLe v u → N.ReachLe t v → (∀ w ∈ q.vertices, N.AreComparable v w) → v ∈ q.vertices
  | u, _, .nil _, hvu, htu, _ => by
    obtain rfl : v = u := hvu.antisymm htu
    exact @Quiver.Path.start_mem_vertices N.V ⟨N.digraph.AdjHom⟩ _ _ _
  | u, z, .cons (t := y) q' e, hvu, hvz, hcomp => by
    have hy_mem : y ∈ (TauCeti.ArrowWalk.cons q' e).vertices := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl (@Quiver.Path.end_mem_vertices N.V ⟨N.digraph.AdjHom⟩ _ _ q')
    rcases hcomp y hy_mem with hvy | hyv
    · rcases hN.isShortcutFree.eq_or_eq_of_adj_of_reachLe e.down hvz hvy with rfl | rfl
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl (@Quiver.Path.end_mem_vertices N.V ⟨N.digraph.AdjHom⟩ _ _ q')
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton]
        exact .inr rfl
    · have hq' : ∀ w ∈ q'.vertices, N.AreComparable v w := by
        intro w hw
        apply hcomp
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl hw
      have hvq' : v ∈ q'.vertices :=
        mem_vertices_of_reachLe_of_forall_areComparable hN q' hvu hyv hq'
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl hvq'

/-- In a semi-regular network `N`, every inclusion-visible witness `x` for `N.cluster v` is also a
visibility witness for `v` in `N`. -/
theorem IsSemiRegular.isVisibleWitness_of_isInclusionVisibleWitness {N : PhylogeneticNetwork X}
    (hN : N.IsSemiRegular) {v : N.V} {x : X}
    (hx : IsInclusionVisibleWitness N.clusteringSystem (N.cluster v) x) :
    N.IsVisibleWitness v x := by
  intro p _
  have hcomp : ∀ w ∈ p.vertices, N.AreComparable v w := by
    intro w hw
    obtain ⟨_, q, -⟩ :=
      @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ N.root (N.leaf x) p w hw
    have hxw : x ∈ N.cluster w := mem_cluster.mpr (reachLe_iff_nonempty_arrowWalk.mpr ⟨q⟩)
    have hinc := hx.2 (N.cluster w) (N.cluster_mem_clusteringSystem w) hxw
    exact (hN.satisfiesPCC v w).mpr hinc.symm
  exact mem_vertices_of_reachLe_of_forall_areComparable hN p (N.reachLe_root v)
    (mem_cluster.mp hx.1) hcomp

/-- In a semi-regular network `N`, a vertex `v` is visible in `N` if and only if `N.cluster v` is
inclusion-visible in `N.clusteringSystem`. -/
theorem IsSemiRegular.isVisible_iff_isInclusionVisible_cluster {N : PhylogeneticNetwork X}
    (hN : N.IsSemiRegular) {v : N.V} :
    N.IsVisible v ↔ IsInclusionVisible N.clusteringSystem (N.cluster v) :=
  ⟨IsVisible.isInclusionVisible_cluster,
    fun ⟨x, hx⟩ ↦ ⟨x, hN.isVisibleWitness_of_isInclusionVisibleWitness hx⟩⟩

end VisibilityCorrespondence

/-! ### 2. Normal network characterization -/

section NormalCharacterization

variable {X : Type u} [Fintype X]

/-- A phylogenetic network `N` is normal if and only if it is semi-regular and every cluster in
`N.clusteringSystem` is inclusion-visible in `N.clusteringSystem`. -/
theorem isNormal_iff_isSemiRegular_and_forall_isInclusionVisible {N : PhylogeneticNetwork X} :
    N.IsNormal ↔
      N.IsSemiRegular ∧ ∀ C ∈ N.clusteringSystem, IsInclusionVisible N.clusteringSystem C := by
  constructor
  · intro hN
    refine ⟨hN.isSemiRegular, fun C hC ↦ ?_⟩
    obtain ⟨v, rfl⟩ := mem_clusteringSystem.mp hC
    exact (hN.isTreeChild.isVisible v).isInclusionVisible_cluster
  · rintro ⟨hsr, hvis⟩
    rw [isNormal_iff_isShortcutFree_and_forall_isVisible]
    refine ⟨hsr.isShortcutFree, fun v ↦ ?_⟩
    exact (hsr.isVisible_iff_isInclusionVisible_cluster).mpr
      (hvis (N.cluster v) (N.cluster_mem_clusteringSystem v))

/-- A phylogenetic network `N` is normal if and only if it is semi-regular and `N.clusteringSystem`
has the NOC property. -/
theorem isNormal_iff_isSemiRegular_and_hasNOCProperty {N : PhylogeneticNetwork X} :
    N.IsNormal ↔ N.IsSemiRegular ∧ HasNOCProperty N.clusteringSystem := by
  rw [isNormal_iff_isSemiRegular_and_forall_isInclusionVisible,
    forall_isInclusionVisible_iff_hasNOCProperty]

/-- Three-way equivalence for normality of a phylogenetic network `N`: normality, semi-regularity
with inclusion-visibility of all clusters, and semi-regularity with the NOC property on
`N.clusteringSystem`. -/
theorem tfae_isNormal (N : PhylogeneticNetwork X) :
    List.TFAE [N.IsNormal,
      N.IsSemiRegular ∧ ∀ C ∈ N.clusteringSystem, IsInclusionVisible N.clusteringSystem C,
      N.IsSemiRegular ∧ HasNOCProperty N.clusteringSystem] := by
  tfae_have 1 ↔ 2 := isNormal_iff_isSemiRegular_and_forall_isInclusionVisible
  tfae_have 1 ↔ 3 := isNormal_iff_isSemiRegular_and_hasNOCProperty
  tfae_finish

end NormalCharacterization

/-! ### 3. Cover digraph, Hasse network, and regular networks -/

section HasseDigraph

variable {X : Type u}

/-- The cover digraph (Hasse diagram) of a set family `ℭ`: vertices are the members of `ℭ`, with
an arc from `A` to `B` when `B.1 ⊂ A.1` and no member `C ∈ ℭ` lies strictly between them. -/
def hasseDigraph (ℭ : Finset (Finset X)) : Digraph {C : Finset X // C ∈ ℭ} where
  Adj A B := CoversIn ℭ A.1 B.1

/-- Definitional unfolding of `PhylogeneticNetwork.hasseDigraph`. -/
lemma hasseDigraph_def (ℭ : Finset (Finset X)) :
    hasseDigraph ℭ = { Adj := fun A B : {C : Finset X // C ∈ ℭ} ↦ CoversIn ℭ A.1 B.1 } :=
  rfl

/-- Adjacency characterization for `PhylogeneticNetwork.hasseDigraph`. -/
@[simp, grind =] theorem hasseDigraph_adj {ℭ : Finset (Finset X)}
    {A B : {C : Finset X // C ∈ ℭ}} :
    (hasseDigraph ℭ).Adj A B ↔ B.1 ⊂ A.1 ∧ ¬ ∃ C ∈ ℭ, B.1 ⊂ C ∧ C ⊂ A.1 :=
  .rfl

/-- In `hasseDigraph ℭ`, adjacency from `A` to `B` coincides with `CoversIn ℭ A.1 B.1`. -/
theorem hasseDigraph_adj_iff_coversIn {ℭ : Finset (Finset X)}
    {A B : {C : Finset X // C ∈ ℭ}} :
    (hasseDigraph ℭ).Adj A B ↔ CoversIn ℭ A.1 B.1 :=
  .rfl

/-- In `hasseDigraph ℭ`, adjacency from `A` to `B` coincides with Mathlib's order-theoretic cover
relation `B ⋖ A` on `{C : Finset X // C ∈ ℭ}`. -/
theorem hasseDigraph_adj_iff_covBy {ℭ : Finset (Finset X)}
    {A B : {C : Finset X // C ∈ ℭ}} :
    (hasseDigraph ℭ).Adj A B ↔ B ⋖ A :=
  coversIn_iff_covBy

/-- Directed reachability in `hasseDigraph ℭ` coincides with reverse subset inclusion. -/
theorem reflTransGen_hasseDigraph_iff {ℭ : Finset (Finset X)} {A B : {C : Finset X // C ∈ ℭ}} :
    Relation.ReflTransGen (hasseDigraph ℭ).Adj A B ↔ B.1 ⊆ A.1 := by
  constructor
  · intro h
    induction h with
    | refl => exact Finset.Subset.rfl
    | tail _ hbc ih => exact (hasseDigraph_adj.mp hbc).1.subset.trans ih
  · intro hBA
    have haux : ∀ n : ℕ, ∀ A B : {C : Finset X // C ∈ ℭ},
        A.1.card - B.1.card = n → B.1 ⊆ A.1 →
          Relation.ReflTransGen (hasseDigraph ℭ).Adj A B := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro A B hn hsub
        rcases _root_.eq_or_ssubset_of_subset hsub with hEq | hssub
        · obtain rfl : A = B := Subtype.ext hEq.symm
          exact .refl
        · by_cases hmid : ∃ C ∈ ℭ, B.1 ⊂ C ∧ C ⊂ A.1
          · obtain ⟨C, hC, hBC, hCA⟩ := hmid
            let C' : {C : Finset X // C ∈ ℭ} := ⟨C, hC⟩
            have hlt₁ : C.card - B.1.card < n := by
              have h1 := Finset.card_lt_card hBC
              have h2 := Finset.card_lt_card hCA
              omega
            have hlt₂ : A.1.card - C.card < n := by
              have h1 := Finset.card_lt_card hBC
              have h2 := Finset.card_lt_card hCA
              omega
            exact (ih _ hlt₂ A C' rfl hCA.subset).trans (ih _ hlt₁ C' B rfl hBC.subset)
          · exact Relation.ReflTransGen.single ⟨hssub, hmid⟩
    exact haux _ A B rfl hBA

/-- Nonempty directed reachability in `hasseDigraph ℭ` coincides with strict subset inclusion. -/
theorem transGen_hasseDigraph_iff {ℭ : Finset (Finset X)} {A B : {C : Finset X // C ∈ ℭ}} :
    Relation.TransGen (hasseDigraph ℭ).Adj A B ↔ B.1 ⊂ A.1 := by
  constructor
  · intro h
    induction h with
    | single h => exact (hasseDigraph_adj.mp h).1
    | tail _ hbc ih => exact (hasseDigraph_adj.mp hbc).1.trans ih
  · intro hssub
    have hrt : Relation.ReflTransGen (hasseDigraph ℭ).Adj A B :=
      reflTransGen_hasseDigraph_iff.mpr hssub.subset
    have hne : A ≠ B := fun h ↦ hssub.ne (congrArg Subtype.val h).symm
    rcases reflTransGen_iff_eq_or_transGen.mp hrt with rfl | htr
    · exact (hne rfl).elim
    · exact htr

/-- The cover digraph `hasseDigraph ℭ` is acyclic. -/
theorem isAcyclic_hasseDigraph (ℭ : Finset (Finset X)) : (hasseDigraph ℭ).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro A hAA
  exact (transGen_hasseDigraph_iff.mp hAA).false

end HasseDigraph

section HasseNetwork

variable {X : Type u} [Fintype X]

/-- The Hasse diagram phylogenetic network `hasseNetwork hℭ` realizing a clustering system `ℭ`. -/
abbrev hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    PhylogeneticNetwork X where
  V := {C : Finset X // C ∈ ℭ}
  digraph := hasseDigraph ℭ
  isAcyclic := isAcyclic_hasseDigraph ℭ
  existsUnique_root := by
    let ρ : {C : Finset X // C ∈ ℭ} := ⟨Finset.univ, hℭ.univ_mem⟩
    refine ⟨ρ, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · have hssub : Finset.univ ⊂ A.1 := (hasseDigraph_adj.mp hA).1
      exact hssub.not_subset (Finset.subset_univ A.1)
    · by_contra hne
      have hrt : Relation.ReflTransGen (hasseDigraph ℭ).Adj ρ A :=
        reflTransGen_hasseDigraph_iff.mpr (Finset.subset_univ A.1)
      have htr : Relation.TransGen (hasseDigraph ℭ).Adj ρ A := by
        rcases reflTransGen_iff_eq_or_transGen.mp hrt with heq | htr
        · exact (hne heq).elim
        · exact htr
      obtain ⟨B, -, hBA⟩ := TransGen.tail'_iff.mp htr
      exact hA B hBA
  leaf := ⟨fun x ↦ ⟨{x}, hℭ.singleton_mem x⟩,
    fun _ _ h ↦ Finset.singleton_injective (congrArg Subtype.val h)⟩
  range_leaf := by
    ext A
    simp only [Set.mem_range, Digraph.mem_leafSet_iff, Digraph.isSink_iff]
    constructor
    · rintro ⟨x, rfl⟩ B hB
      have hssub : B.1 ⊂ ({x} : Finset X) := (hasseDigraph_adj.mp hB).1
      rw [Finset.ssubset_singleton_iff] at hssub
      exact hℭ.empty_notMem (hssub ▸ B.2)
    · intro hsink
      obtain ⟨x, hxA⟩ := hℭ.nonempty_of_mem A.2
      have hsub : ({x} : Finset X) ⊆ A.1 := Finset.singleton_subset_iff.mpr hxA
      rcases _root_.eq_or_ssubset_of_subset hsub with hEq | hssub
      · exact ⟨x, Subtype.ext hEq⟩
      · have htr : Relation.TransGen (hasseDigraph ℭ).Adj A ⟨{x}, hℭ.singleton_mem x⟩ :=
          transGen_hasseDigraph_iff.mpr hssub
        obtain ⟨B, hAB, -⟩ := TransGen.head'_iff.mp htr
        exact (hsink B hAB).elim

/-- The underlying vertex type of `hasseNetwork hℭ` is `{C : Finset X // C ∈ ℭ}`. -/
lemma hasseNetwork_V {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).V = {C : Finset X // C ∈ ℭ} :=
  rfl

/-- The underlying digraph of `hasseNetwork hℭ` is `hasseDigraph ℭ`. -/
lemma hasseNetwork_digraph {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).digraph = hasseDigraph ℭ :=
  rfl

/-- Leaf `x` in `hasseNetwork hℭ` is `⟨{x}, hℭ.singleton_mem x⟩`. -/
lemma hasseNetwork_leaf {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) (x : X) :
    (hasseNetwork hℭ).leaf x = ⟨{x}, hℭ.singleton_mem x⟩ :=
  rfl

/-- The unique root of `hasseNetwork hℭ` is `⟨Finset.univ, hℭ.univ_mem⟩`. -/
@[simp] theorem root_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).root = ⟨Finset.univ, hℭ.univ_mem⟩ := by
  symm
  refine (hasseNetwork hℭ).eq_root_of_isSource fun A hA ↦ ?_
  exact (hasseDigraph_adj.mp hA).1.not_subset (Finset.subset_univ A.1)

/-- Reachability in `hasseNetwork hℭ` coincides with subset inclusion. -/
@[simp] theorem reachLe_hasseNetwork_iff {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ)
    {A B : {C : Finset X // C ∈ ℭ}} :
    (hasseNetwork hℭ).ReachLe A B ↔ A.1 ⊆ B.1 := by
  rw [reachLe_iff]
  exact reflTransGen_hasseDigraph_iff

/-- The cluster of vertex `A` in `hasseNetwork hℭ` is `A.1`. -/
@[simp] theorem cluster_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ)
    (A : {C : Finset X // C ∈ ℭ}) :
    (hasseNetwork hℭ).cluster A = A.1 := by
  ext x
  rw [mem_cluster, hasseNetwork_leaf, reachLe_hasseNetwork_iff]
  exact Finset.singleton_subset_iff

/-- The clustering system of `hasseNetwork hℭ` is `ℭ`. -/
@[simp] theorem clusteringSystem_hasseNetwork {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).clusteringSystem = ℭ := by
  ext C
  simp only [mem_clusteringSystem, cluster_hasseNetwork]
  exact ⟨fun ⟨A, hA⟩ ↦ hA ▸ A.2, fun hC ↦ ⟨⟨C, hC⟩, rfl⟩⟩

/-- `hasseNetwork hℭ` realizes `ℭ`. -/
theorem realizes_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).Realizes ℭ :=
  realizes_iff.mpr (clusteringSystem_hasseNetwork hℭ)

/-- Every Hasse network `hasseNetwork hℭ` is shortcut-free. -/
theorem isShortcutFree_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).IsShortcutFree := by
  rw [isShortcutFree_iff_forall_adj_reachLe]
  intro A B W hAB hBW hWA
  obtain ⟨-, hno⟩ := hasseDigraph_adj.mp hAB
  rw [reachLe_hasseNetwork_iff] at hBW hWA
  rcases _root_.eq_or_ssubset_of_subset hBW with hEq1 | hssub1
  · exact .inr (Subtype.ext hEq1.symm)
  · rcases _root_.eq_or_ssubset_of_subset hWA with hEq2 | hssub2
    · exact .inl (Subtype.ext hEq2)
    · exact (hno ⟨W.1, W.2, hssub1, hssub2⟩).elim

/-- Every Hasse network `hasseNetwork hℭ` satisfies the path-comparability condition (PCC). -/
theorem satisfiesPCC_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).SatisfiesPCC := by
  intro A B
  rw [areComparable_iff, reachLe_hasseNetwork_iff, reachLe_hasseNetwork_iff,
    cluster_hasseNetwork, cluster_hasseNetwork]

/-- Every Hasse network `hasseNetwork hℭ` is semi-regular. -/
theorem isSemiRegular_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).IsSemiRegular :=
  ⟨isShortcutFree_hasseNetwork hℭ, satisfiesPCC_hasseNetwork hℭ⟩

/-- Every Hasse network `hasseNetwork hℭ` is strong-phylogenetic (has no vertex of outdegree `1`).
-/
theorem isStrongPhylogenetic_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).IsStrongPhylogenetic := by
  rw [isStrongPhylogenetic_iff]
  intro A hdeg
  rw [Digraph.outDegree_def] at hdeg
  have hne : ((hasseNetwork hℭ).digraph.outNeighborSet A).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    omega
  obtain ⟨B, hAB⟩ := hne
  rw [Digraph.mem_outNeighborSet_iff] at hAB
  have hBA_ssub : B.1 ⊂ A.1 := (hasseDigraph_adj.mp hAB).1
  obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp hBA_ssub.not_subset
  let Sx : {C : Finset X // C ∈ ℭ} := ⟨{x}, hℭ.singleton_mem x⟩
  have hSx_ssub : Sx.1 ⊂ A.1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hxA, fun hEq ↦ ?_⟩
    have hB_emp : B.1 ⊂ ({x} : Finset X) := show B.1 ⊂ Sx.1 from hEq ▸ hBA_ssub
    rw [Finset.ssubset_singleton_iff] at hB_emp
    exact hℭ.empty_notMem (hB_emp ▸ B.2)
  have htr : Relation.TransGen (hasseDigraph ℭ).Adj A Sx :=
    transGen_hasseDigraph_iff.mpr hSx_ssub
  obtain ⟨B', hAB', hB'Sx⟩ := TransGen.head'_iff.mp htr
  have hB'_mem : B' ∈ (hasseNetwork hℭ).digraph.outNeighborSet A :=
    Digraph.mem_outNeighborSet_iff.mpr hAB'
  have hB_mem : B ∈ (hasseNetwork hℭ).digraph.outNeighborSet A :=
    Digraph.mem_outNeighborSet_iff.mpr hAB
  have hBB' : B' = B :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mp hdeg.le hB'_mem hB_mem
  have hsub : Sx.1 ⊆ B.1 := reflTransGen_hasseDigraph_iff.mp (hBB' ▸ hB'Sx)
  exact hxB (hsub (Finset.mem_singleton_self x))

/-- The canonical Hasse network associated to a phylogenetic network `N`. -/
@[reducible] noncomputable def hasseOfNetwork (N : PhylogeneticNetwork X) :
    PhylogeneticNetwork X :=
  hasseNetwork N.isClusteringSystem_clusteringSystem

/-- Definitional unfolding of `PhylogeneticNetwork.hasseOfNetwork`. -/
lemma hasseOfNetwork_def (N : PhylogeneticNetwork X) :
    N.hasseOfNetwork = hasseNetwork N.isClusteringSystem_clusteringSystem :=
  rfl

/-- A phylogenetic network `N` is regular if it is isomorphic to `N.hasseOfNetwork`. -/
def IsRegular (N : PhylogeneticNetwork X) : Prop := Nonempty (N.Iso N.hasseOfNetwork)

/-- Definitional unfolding of `PhylogeneticNetwork.IsRegular`. -/
lemma isRegular_def (N : PhylogeneticNetwork X) :
    N.IsRegular = Nonempty (N.Iso N.hasseOfNetwork) :=
  rfl

/-- Characterization of `PhylogeneticNetwork.IsRegular`. -/
@[grind =] theorem isRegular_iff {N : PhylogeneticNetwork X} :
    N.IsRegular ↔ Nonempty (N.Iso N.hasseOfNetwork) :=
  .rfl

private def hasseNetworkIsoOfEq {ℭ ℭ' : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ)
    (hℭ' : IsClusteringSystem ℭ') (hEq : ℭ = ℭ') :
    (hasseNetwork hℭ).Iso (hasseNetwork hℭ') := by
  subst hEq
  exact Iso.refl (hasseNetwork hℭ)

/-- Every Hasse network `hasseNetwork hℭ` is regular. -/
theorem isRegular_hasseNetwork {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    (hasseNetwork hℭ).IsRegular :=
  ⟨hasseNetworkIsoOfEq hℭ (hasseNetwork hℭ).isClusteringSystem_clusteringSystem
    (clusteringSystem_hasseNetwork hℭ).symm⟩

/-- Network isomorphisms preserve and reflect regularity. -/
theorem Iso.isRegular_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N.IsRegular ↔ N'.IsRegular := by
  let η : N.hasseOfNetwork.Iso N'.hasseOfNetwork :=
    hasseNetworkIsoOfEq N.isClusteringSystem_clusteringSystem
      N'.isClusteringSystem_clusteringSystem ψ.clusteringSystem_eq.symm
  constructor
  · rintro ⟨φ⟩
    exact ⟨Iso.trans (Iso.symm ψ) (Iso.trans φ η)⟩
  · rintro ⟨φ⟩
    exact ⟨Iso.trans ψ (Iso.trans φ (Iso.symm η))⟩

/-- Every regular realization `N` of a clustering system `ℭ` is isomorphic to `hasseNetwork hℭ`.
-/
theorem IsRegular.iso_hasseNetwork {N : PhylogeneticNetwork X} (hreg : N.IsRegular)
    {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) (hreal : N.Realizes ℭ) :
    Nonempty (N.Iso (hasseNetwork hℭ)) := by
  obtain ⟨φ⟩ := hreg
  exact ⟨Iso.trans φ (hasseNetworkIsoOfEq N.isClusteringSystem_clusteringSystem hℭ
    (realizes_iff.mp hreal))⟩

/-- Any two regular networks with the same clustering system are isomorphic. -/
theorem IsRegular.iso_of_clusteringSystem_eq {N₁ N₂ : PhylogeneticNetwork X}
    (h₁ : N₁.IsRegular) (h₂ : N₂.IsRegular) (hC : N₁.clusteringSystem = N₂.clusteringSystem) :
    Nonempty (N₁.Iso N₂) := by
  obtain ⟨φ₁⟩ := h₁
  obtain ⟨φ₂⟩ := h₂
  let η := hasseNetworkIsoOfEq N₁.isClusteringSystem_clusteringSystem
    N₂.isClusteringSystem_clusteringSystem hC
  exact ⟨Iso.trans φ₁ (Iso.trans η (Iso.symm φ₂))⟩

/-- A phylogenetic network is regular if and only if it is semi-regular and strong-phylogenetic. -/
theorem isRegular_iff_isSemiRegular_and_isStrongPhylogenetic {N : PhylogeneticNetwork X} :
    N.IsRegular ↔ N.IsSemiRegular ∧ N.IsStrongPhylogenetic := by
  constructor
  · rintro ⟨ψ⟩
    exact ⟨ψ.isSemiRegular_iff.mp (isSemiRegular_hasseNetwork _),
      ψ.isStrongPhylogenetic_iff.mp (isStrongPhylogenetic_hasseNetwork _)⟩
  · rintro ⟨hsr, hsp⟩
    have hinj : Function.Injective (fun v : N.V ↦
        (⟨N.cluster v, N.cluster_mem_clusteringSystem v⟩ :
          {C : Finset X // C ∈ N.clusteringSystem})) := by
      have hcluster_inj : ∀ {u v : N.V}, N.cluster u = N.cluster v → u = v := by
        intro u v huv
        by_contra hne
        have hcomp : N.AreComparable u v :=
          (hsr.satisfiesPCC u v).mpr (.inl huv.subset)
        have haux : ∀ {a b : N.V}, N.cluster a = N.cluster b → N.ReachLe a b → a ≠ b → False := by
          intro a b hab hle hne_ab
          rw [reachLe_iff] at hle
          have htr : Relation.TransGen N.digraph.Adj b a := by
            rcases reflTransGen_iff_eq_or_transGen.mp hle with heq | htr
            · exact (hne_ab heq).elim
            · exact htr
          obtain ⟨w, hbw, hwa⟩ := TransGen.head'_iff.mp htr
          have hpos : 0 < N.digraph.outDegree b := by
            rw [Digraph.outDegree_def]
            exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, Digraph.mem_outNeighborSet_iff.mpr hbw⟩
          have hgt : 1 < N.digraph.outDegree b := by
            have := hsp b
            omega
          rw [Digraph.outDegree_def, Set.one_lt_ncard_iff (Set.toFinite _)] at hgt
          obtain ⟨x₁, x₂, hx₁, hx₂, hxne⟩ := hgt
          have hex_other : ∃ w' : N.V, w' ≠ w ∧ N.digraph.Adj b w' := by
            by_cases hx₁w : x₁ = w
            · exact ⟨x₂, hx₁w ▸ hxne.symm, Digraph.mem_outNeighborSet_iff.mp hx₂⟩
            · exact ⟨x₁, hx₁w, Digraph.mem_outNeighborSet_iff.mp hx₁⟩
          obtain ⟨w', hw'w, hbw'⟩ := hex_other
          have hcw'_sub : N.cluster w' ⊆ N.cluster w :=
            calc
              N.cluster w' ⊆ N.cluster b := cluster_mono (ReachLe.of_adj hbw')
              _ = N.cluster a := hab.symm
              _ ⊆ N.cluster w := cluster_mono (reachLe_iff.mpr hwa)
          have hcomp_ww' : N.AreComparable w' w :=
            (hsr.satisfiesPCC w' w).mpr (.inl hcw'_sub)
          rcases hcomp_ww' with hw'w_le | hww'_le
          · rcases hsr.isShortcutFree.eq_or_eq_of_adj_of_reachLe hbw' hw'w_le
              (ReachLe.of_adj hbw) with rfl | hEq
            · exact N.isAcyclic.isLoopless.ne_of_adj hbw rfl
            · exact hw'w hEq.symm
          · rcases hsr.isShortcutFree.eq_or_eq_of_adj_of_reachLe hbw hww'_le
              (ReachLe.of_adj hbw') with rfl | hEq
            · exact N.isAcyclic.isLoopless.ne_of_adj hbw' rfl
            · exact hw'w hEq
        rcases hcomp with huv_le | hvu_le
        · exact haux huv huv_le hne
        · exact haux huv.symm hvu_le (Ne.symm hne)
      intro u v h
      exact hcluster_inj (congrArg Subtype.val h)
    have hsurj : Function.Surjective (fun v : N.V ↦
        (⟨N.cluster v, N.cluster_mem_clusteringSystem v⟩ :
          {C : Finset X // C ∈ N.clusteringSystem})) := by
      rintro ⟨C, hC⟩
      obtain ⟨v, hv⟩ := mem_clusteringSystem.mp hC
      exact ⟨v, Subtype.ext hv⟩
    let e := Equiv.ofBijective _ ⟨hinj, hsurj⟩
    refine ⟨{
      toEquiv := e
      map_rel_iff' := by
        intro u v
        dsimp only [e]
        simp only [hasseDigraph_adj]
        constructor
        · rintro ⟨hvu_ssub, hno⟩
          have hcomp : N.AreComparable v u :=
            (hsr.satisfiesPCC v u).mpr (.inl hvu_ssub.subset)
          have hvu_le : N.ReachLe v u := by
            rcases hcomp with hle | hle
            · exact hle
            · exact (hvu_ssub.not_subset (cluster_mono hle)).elim
          have huv_ne : u ≠ v := fun h ↦ hvu_ssub.ne (congrArg N.cluster h.symm)
          have htr : Relation.TransGen N.digraph.Adj u v := by
            rcases reflTransGen_iff_eq_or_transGen.mp (reachLe_iff.mp hvu_le) with rfl | htr
            · exact (huv_ne rfl).elim
            · exact htr
          obtain ⟨w, huw, hwv⟩ := TransGen.head'_iff.mp htr
          by_cases hwv_eq : w = v
          · exact hwv_eq ▸ huw
          · exfalso
            have hvw_ssub : N.cluster v ⊂ N.cluster w := by
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨cluster_mono (reachLe_iff.mpr hwv), fun hEq ↦ hwv_eq ?_⟩
              exact hinj (Subtype.ext hEq.symm)
            have hwu_ssub : N.cluster w ⊂ N.cluster u := by
              refine Finset.ssubset_iff_subset_ne.mpr
                ⟨cluster_mono (ReachLe.of_adj huw), fun hEq ↦ ?_⟩
              exact N.isAcyclic.isLoopless.ne_of_adj huw (hinj (Subtype.ext hEq)).symm
            exact hno ⟨N.cluster w, N.cluster_mem_clusteringSystem w, hvw_ssub, hwu_ssub⟩
        · intro huv
          refine ⟨Finset.ssubset_iff_subset_ne.mpr
            ⟨cluster_mono (ReachLe.of_adj huv), fun hEq ↦ ?_⟩, ?_⟩
          · exact N.isAcyclic.isLoopless.ne_of_adj huv (hinj (Subtype.ext hEq)).symm
          · rintro ⟨C, hC, hvc, hcu⟩
            obtain ⟨w, rfl⟩ := mem_clusteringSystem.mp hC
            have hvw_le : N.ReachLe v w := by
              rcases (hsr.satisfiesPCC v w).mpr (.inl hvc.subset) with hle | hle
              · exact hle
              · exact (hvc.not_subset (cluster_mono hle)).elim
            have hwu_le : N.ReachLe w u := by
              rcases (hsr.satisfiesPCC w u).mpr (.inl hcu.subset) with hle | hle
              · exact hle
              · exact (hcu.not_subset (cluster_mono hle)).elim
            rcases hsr.isShortcutFree.eq_or_eq_of_adj_of_reachLe huv hvw_le hwu_le with rfl | rfl
            · exact hcu.ne rfl
            · exact hvc.ne rfl
      map_leaf := fun x ↦ by
        dsimp only [e]
        exact Subtype.ext (N.cluster_leaf x) }⟩

/-- For normal networks, regularity is equivalent to being strong-phylogenetic. -/
theorem IsNormal.isRegular_iff_isStrongPhylogenetic {N : PhylogeneticNetwork X}
    (hN : N.IsNormal) : N.IsRegular ↔ N.IsStrongPhylogenetic := by
  rw [isRegular_iff_isSemiRegular_and_isStrongPhylogenetic]
  exact and_iff_right hN.isSemiRegular

/-- In any regular phylogenetic network, the number of vertices equals the number of distinct
clusters. -/
theorem IsRegular.card_vertex_eq_card_clusteringSystem {N : PhylogeneticNetwork X}
    (hreg : N.IsRegular) : Fintype.card N.V = N.clusteringSystem.card := by
  obtain ⟨ψ⟩ := hreg
  rw [Fintype.card_congr ψ.toEquiv]
  convert Fintype.card_coe N.clusteringSystem

end HasseNetwork

/-! ### 4. NOC characterization of normal and tree-child realizability -/

section RealizabilityCharacterization

variable {X : Type u} [Fintype X]

/-- If every cluster of a clustering system `ℭ` is inclusion-visible in `ℭ`, then `hasseNetwork hℭ`
is a normal network. -/
theorem isNormal_hasseNetwork_of_forall_isInclusionVisible {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (hvis : ∀ C ∈ ℭ, IsInclusionVisible ℭ C) :
    (hasseNetwork hℭ).IsNormal := by
  rw [isNormal_iff_isSemiRegular_and_forall_isInclusionVisible, clusteringSystem_hasseNetwork]
  exact ⟨isSemiRegular_hasseNetwork hℭ, hvis⟩

/-- If a clustering system `ℭ` has the NOC property, then `hasseNetwork hℭ` is a normal network. -/
theorem isNormal_hasseNetwork_of_hasNOCProperty {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) (hnoc : HasNOCProperty ℭ) :
    (hasseNetwork hℭ).IsNormal :=
  isNormal_hasseNetwork_of_forall_isInclusionVisible hℭ
    (forall_isInclusionVisible_iff_hasNOCProperty.mpr hnoc)

/-- The clustering system of any tree-child network satisfies the NOC property. -/
theorem IsTreeChild.hasNOCProperty_clusteringSystem {N : PhylogeneticNetwork X}
    (htc : N.IsTreeChild) : HasNOCProperty N.clusteringSystem := by
  rw [← forall_isInclusionVisible_iff_hasNOCProperty]
  intro C hC
  obtain ⟨v, rfl⟩ := mem_clusteringSystem.mp hC
  exact (htc.isVisible v).isInclusionVisible_cluster

/-- The clustering system of any normal network satisfies the NOC property. -/
theorem IsNormal.hasNOCProperty_clusteringSystem {N : PhylogeneticNetwork X} (hN : N.IsNormal) :
    HasNOCProperty N.clusteringSystem :=
  hN.isTreeChild.hasNOCProperty_clusteringSystem

/-- A clustering system `ℭ` is realized by some normal network if and only if `ℭ` has the NOC
property. -/
theorem hasNOCProperty_iff_exists_isNormal_realizes {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    HasNOCProperty ℭ ↔ ∃ N : PhylogeneticNetwork X, N.IsNormal ∧ N.clusteringSystem = ℭ := by
  constructor
  · intro hnoc
    exact ⟨hasseNetwork hℭ, isNormal_hasseNetwork_of_hasNOCProperty hℭ hnoc,
      clusteringSystem_hasseNetwork hℭ⟩
  · rintro ⟨N, hN, rfl⟩
    exact hN.hasNOCProperty_clusteringSystem

/-- A clustering system `ℭ` is realized by some tree-child network if and only if `ℭ` has the NOC
property. -/
theorem hasNOCProperty_iff_exists_isTreeChild_realizes {ℭ : Finset (Finset X)}
    (hℭ : IsClusteringSystem ℭ) :
    HasNOCProperty ℭ ↔ ∃ N : PhylogeneticNetwork X, N.IsTreeChild ∧ N.clusteringSystem = ℭ := by
  constructor
  · intro hnoc
    exact ⟨hasseNetwork hℭ, (isNormal_hasseNetwork_of_hasNOCProperty hℭ hnoc).isTreeChild,
      clusteringSystem_hasseNetwork hℭ⟩
  · rintro ⟨N, htc, rfl⟩
    exact htc.hasNOCProperty_clusteringSystem

/-- Four-way equivalence for clustering systems `ℭ`: inclusion-visibility of every cluster, the NOC
property, realizability by a normal network, and realizability by a tree-child network. -/
theorem tfae_clusteringSystem_noc {ℭ : Finset (Finset X)} (hℭ : IsClusteringSystem ℭ) :
    List.TFAE [∀ C ∈ ℭ, IsInclusionVisible ℭ C,
      HasNOCProperty ℭ,
      ∃ N : PhylogeneticNetwork X, N.IsNormal ∧ N.clusteringSystem = ℭ,
      ∃ N : PhylogeneticNetwork X, N.IsTreeChild ∧ N.clusteringSystem = ℭ] := by
  tfae_have 1 ↔ 2 := forall_isInclusionVisible_iff_hasNOCProperty
  tfae_have 2 ↔ 3 := hasNOCProperty_iff_exists_isNormal_realizes hℭ
  tfae_have 2 ↔ 4 := hasNOCProperty_iff_exists_isTreeChild_realizes hℭ
  tfae_finish

end RealizabilityCharacterization

/-! ### 5. Quadratic cluster and vertex bounds, hereditary realizability, and benchmark -/

section QuadraticBoundsAndHereditary

variable {X : Type u} [Fintype X]

/-- Any tree-child network on an `n`-element leaf set has at most `n * (n + 1) / 2` distinct
clusters. -/
theorem IsTreeChild.card_clusteringSystem_le {N : PhylogeneticNetwork X} (htc : N.IsTreeChild) :
    N.clusteringSystem.card ≤ Fintype.card X * (Fintype.card X + 1) / 2 :=
  card_le_of_hasNOCProperty htc.hasNOCProperty_clusteringSystem

/-- Any normal network on an `n`-element leaf set has at most `n * (n + 1) / 2` distinct
clusters. -/
theorem IsNormal.card_clusteringSystem_le {N : PhylogeneticNetwork X} (hN : N.IsNormal) :
    N.clusteringSystem.card ≤ Fintype.card X * (Fintype.card X + 1) / 2 :=
  hN.isTreeChild.card_clusteringSystem_le

/-- Any regular tree-child network on an `n`-element leaf set has at most `n * (n + 1) / 2`
vertices. -/
theorem IsTreeChild.card_vertex_le_of_isRegular {N : PhylogeneticNetwork X}
    (htc : N.IsTreeChild) (hreg : N.IsRegular) :
    Fintype.card N.V ≤ Fintype.card X * (Fintype.card X + 1) / 2 := by
  rw [hreg.card_vertex_eq_card_clusteringSystem]
  exact htc.card_clusteringSystem_le

/-- Any regular normal network on an `n`-element leaf set has at most `n * (n + 1) / 2`
vertices. -/
theorem IsNormal.card_vertex_le_of_isRegular {N : PhylogeneticNetwork X} (hN : N.IsNormal)
    (hreg : N.IsRegular) :
    Fintype.card N.V ≤ Fintype.card X * (Fintype.card X + 1) / 2 :=
  hN.isTreeChild.card_vertex_le_of_isRegular hreg

/-- Sharpness of the quadratic cluster and vertex bounds: for every nonempty finite leaf type `X`,
there exists a normal regular network achieving `n * (n + 1) / 2` clusters and vertices. -/
theorem exists_isNormal_isRegular_card_clusteringSystem_and_vertex_eq [Nonempty X] :
    ∃ N : PhylogeneticNetwork X, N.IsNormal ∧ N.IsRegular ∧
      N.clusteringSystem.card = Fintype.card X * (Fintype.card X + 1) / 2 ∧
      Fintype.card N.V = Fintype.card X * (Fintype.card X + 1) / 2 := by
  obtain ⟨ℭ, hℭ, hnoc, hcard⟩ := exists_isClusteringSystem_hasNOCProperty_card_eq (X := X)
  refine ⟨hasseNetwork hℭ, isNormal_hasseNetwork_of_hasNOCProperty hℭ hnoc,
    isRegular_hasseNetwork hℭ, ?_, ?_⟩
  · rw [clusteringSystem_hasseNetwork, hcard]
  · rw [(isRegular_hasseNetwork hℭ).card_vertex_eq_card_clusteringSystem,
      clusteringSystem_hasseNetwork, hcard]

/-- Hereditary normal-realizability: if `ℭ'` is a clustering system contained in the clustering
system of a tree-child network `N`, then `ℭ'` is realized by a normal network. -/
theorem exists_isNormal_realizes_of_subset {N : PhylogeneticNetwork X} (htc : N.IsTreeChild)
    {ℭ' : Finset (Finset X)} (hℭ' : IsClusteringSystem ℭ') (hsub : ℭ' ⊆ N.clusteringSystem) :
    ∃ N' : PhylogeneticNetwork X, N'.IsNormal ∧ N'.clusteringSystem = ℭ' :=
  (hasNOCProperty_iff_exists_isNormal_realizes hℭ').mp
    (htc.hasNOCProperty_clusteringSystem.mono hsub)

/-- `cherryNetworkFinTwo` is regular, because it is normal and strong-phylogenetic. -/
theorem isRegular_cherryNetworkFinTwo : cherryNetworkFinTwo.IsRegular :=
  isNormal_cherryNetworkFinTwo.isRegular_iff_isStrongPhylogenetic.mpr
    cherryNetworkFinTwo_properties.1

end QuadraticBoundsAndHereditary

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
