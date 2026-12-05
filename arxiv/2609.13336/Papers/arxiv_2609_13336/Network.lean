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

public import Papers.arxiv_2609_13336.Defs

/-!
# Phylogenetic Network Characterizations, Isomorphism Invariance, and Witnesses (`arXiv:2609.13336`)

This module proves the structural characterizations of shortcut-free, tree-child, normal, and
semi-regular networks, full isomorphism invariance for `PhylogeneticNetwork.Iso`, and concrete
intended-domain benchmark networks from Section 2 and Section 4 of Anna Lindeberg and Marc
Hellmuth, *"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`).

## Main declarations

* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isShortcut_iff_exists_intermediate`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isShortcutFree_iff_forall_adj_reachLe`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.IsShortcutFree.eq_or_eq_of_adj_of_reachLe`:
  intermediate-vertex characterizations of shortcuts and shortcut-freeness.
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isTreeChildOf_iff_adj_and_inDegree_eq_one`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isTreeChild_iff_forall_isVisible`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.IsTreeChild.isVisible`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.isNormal_iff_isShortcutFree_and_forall_isVisible`:
  Cardona et al. (2009) Lemma 2 and Theorem 1.
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.IsTreeChild.satisfiesPCC`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.IsNormal.isSemiRegular`:
  Hellmuth et al. (2023) Corollary 14.
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.cluster_eq`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.clusteringSystem_eq`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.isNormal_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.isSemiRegular_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.isPhylogenetic_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.isStrongPhylogenetic_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.isSeparated_iff`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso.reticulationCount_eq`:
  isomorphism invariance of clusters, network classes, and reticulation counts.
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.cherryNetworkFinTwo`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.treeChildWithShortcutNetwork`,
  `Papers.«arxiv-2609.13336».PhylogeneticNetwork.diamondNetwork`:
  concrete finite phylogenetic network witnesses separating normal, tree-child, and shortcut-free
  classes.

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 2 (lines 183–195, Theorem 1):
  `isShortcut_iff_exists_intermediate`, `isShortcutFree_iff_forall_adj_reachLe`,
  `isTreeChild_iff_forall_isVisible` (Cardona et al. 2009, Lemma 2, line 191), and
  `isNormal_iff_isShortcutFree_and_forall_isVisible` (Theorem 1, line 193).
* Section 2 (lines 206–211) & Section 4 (line 388): `Iso` invariance lemmas,
  `IsTreeChild.satisfiesPCC`, and `IsNormal.isSemiRegular` (Hellmuth et al. 2023, Corollary 14).
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

namespace PhylogeneticNetwork

/-! ### 1. Shortcut and visibility characterizations -/

section ShortcutsAndVisibility

variable {X : Type u} [Fintype X]

/-- An arc `(u, v)` is a shortcut if and only if there is a vertex `w` distinct from `u` and `v`
lying on a directed walk from `u` to `v` (`N.ReachLe v w` and `N.ReachLe w u`). -/
theorem isShortcut_iff_exists_intermediate {N : PhylogeneticNetwork X} {u v : N.V} :
    N.IsShortcut u v ↔
      N.digraph.Adj u v ∧ ∃ w : N.V, w ≠ u ∧ w ≠ v ∧ N.ReachLe w u ∧ N.ReachLe v w := by
  constructor
  · rintro ⟨hadj, p, -, hnot⟩
    cases p with
    | nil => exact absurd rfl (N.isAcyclic.isLoopless.ne_of_adj hadj)
    | @cons w _ q e =>
      cases q with
      | nil =>
        change N.digraph.AdjHom u v at e
        have hmem : (⟨u, v, ⟨hadj⟩⟩ : Σ x y : N.V, N.digraph.AdjHom x y) ∈
            ((TauCeti.ArrowWalk.nil u).cons e).arrows := by
          rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
            List.mem_singleton, Subsingleton.elim e ⟨hadj⟩]
        exact (hnot hadj hmem).elim
      | @cons z _ q' e' =>
        have htr : TransGen N.digraph.Adj u w :=
          TransGen.tail' (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩) e'.down
        refine ⟨hadj, w, (N.isAcyclic.ne_of_transGen htr).symm,
          N.isAcyclic.isLoopless.ne_of_adj e.down, ?_, ReachLe.of_adj e.down⟩
        exact reachLe_iff.mpr htr.to_reflTransGen
  · rintro ⟨hadj, w, hwu, hwv, hwu_le, hvw_le⟩
    obtain ⟨q₁⟩ := reachLe_iff_nonempty_arrowWalk.mp hwu_le
    obtain ⟨q₂⟩ := reachLe_iff_nonempty_arrowWalk.mp hvw_le
    refine ⟨hadj, q₁.comp q₂, N.isAcyclic.isPath_arrowWalk _, fun h hmem ↦ ?_⟩
    have hp := N.isAcyclic.isPath_arrowWalk (q₁.comp q₂)
    have heq := hp.eq_cons_of_mem_arrows hmem
    let singleWalk : TauCeti.ArrowWalk N.digraph.AdjHom u v :=
      (TauCeti.ArrowWalk.nil (Q := N.digraph.AdjHom) u).cons ⟨h⟩
    have hlen : (q₁.comp q₂).length = singleWalk.length :=
      congrArg TauCeti.ArrowWalk.length heq
    have hcomp_len : (q₁.comp q₂).length = q₁.length + q₂.length :=
      @Quiver.Path.length_comp N.V ⟨N.digraph.AdjHom⟩ u w q₁ v q₂
    have h1 : 0 < q₁.length := Nat.pos_of_ne_zero fun h0 ↦
      hwu.symm (@Quiver.Path.eq_of_length_zero N.V ⟨N.digraph.AdjHom⟩ u w q₁ h0)
    have h2 : 0 < q₂.length := Nat.pos_of_ne_zero fun h0 ↦
      hwv (@Quiver.Path.eq_of_length_zero N.V ⟨N.digraph.AdjHom⟩ w v q₂ h0)
    have h3 : singleWalk.length = 1 := rfl
    omega

/-- A network is shortcut-free if and only if for every arc `(u, v)` and every intermediate vertex
`w` with `N.ReachLe v w` and `N.ReachLe w u`, we have `w = u ∨ w = v`. -/
theorem isShortcutFree_iff_forall_adj_reachLe {N : PhylogeneticNetwork X} :
    N.IsShortcutFree ↔
      ∀ u v w : N.V, N.digraph.Adj u v → N.ReachLe v w → N.ReachLe w u → w = u ∨ w = v := by
  simp only [isShortcutFree_iff, isShortcut_iff_exists_intermediate, not_and, not_exists]
  constructor
  · intro h u v w hadj hvw hwu
    by_contra hne
    rw [not_or] at hne
    exact h u v hadj w hne.1 hne.2 hwu hvw
  · intro h u v hadj w hwu hwv hle1 hle2
    rcases h u v w hadj hle2 hle1 with rfl | rfl
    exacts [hwu rfl, hwv rfl]

/-- In a shortcut-free network, any vertex lying on a directed path between the endpoints of an arc
`(u, v)` must equal `u` or `v`. -/
theorem IsShortcutFree.eq_or_eq_of_adj_of_reachLe {N : PhylogeneticNetwork X}
    (h : N.IsShortcutFree) {u v w : N.V} (hadj : N.digraph.Adj u v)
    (hvw : N.ReachLe v w) (hwu : N.ReachLe w u) : w = u ∨ w = v :=
  isShortcutFree_iff_forall_adj_reachLe.mp h u v w hadj hvw hwu

/-- `v` is a tree-child of `u` if and only if `(u, v)` is an arc and `v` has indegree `1`. -/
theorem isTreeChildOf_iff_adj_and_inDegree_eq_one {N : PhylogeneticNetwork X} {u v : N.V} :
    N.IsTreeChildOf u v ↔ N.digraph.Adj u v ∧ N.digraph.inDegree v = 1 := by
  rw [isTreeChildOf_iff]
  refine and_congr_right fun huv ↦ ?_
  constructor
  · intro huniq
    have hset : N.digraph.inNeighborSet v = {u} := by
      ext w
      rw [Digraph.mem_inNeighborSet_iff, Set.mem_singleton_iff]
      exact ⟨huniq w, fun hw ↦ hw ▸ huv⟩
    rw [Digraph.inDegree_def, hset, Set.ncard_singleton]
  · intro hdeg w hwv
    have hle : (N.digraph.inNeighborSet v).ncard ≤ 1 := by
      rw [← Digraph.inDegree_def, hdeg]
    exact (Set.ncard_le_one_iff (Set.toFinite _)).mp hle hwv huv

/-- A phylogenetic network is tree-child if and only if every vertex is visible. -/
theorem isTreeChild_iff_forall_isVisible {N : PhylogeneticNetwork X} :
    N.IsTreeChild ↔ ∀ v : N.V, N.IsVisible v := by
  constructor
  · intro htc
    have hind : ∀ n : ℕ, ∀ v : N.V, N.digraph.vertexHeight v = n → N.IsVisible v := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro v hv
        by_cases hleaf : v ∈ Set.range N.leaf
        · obtain ⟨x, rfl⟩ := hleaf
          exact ⟨x, fun p _ ↦ @Quiver.Path.end_mem_vertices N.V ⟨N.digraph.AdjHom⟩ _ _ p⟩
        · obtain ⟨w, hadj, huniq⟩ := htc v hleaf
          have hlt : N.digraph.vertexHeight w < n := by
            have hle := Digraph.succ_vertexHeight_le_of_adj N.isAcyclic hadj
            omega
          obtain ⟨x, hx⟩ := ih (N.digraph.vertexHeight w) hlt w rfl
          refine ⟨x, fun p hp ↦ ?_⟩
          have hw : w ∈ p.vertices := hx p hp
          obtain ⟨p₁, p₂, rfl⟩ :=
            @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩
              N.root (N.leaf x) p w hw
          cases p₁ with
          | nil => exact (N.isSource_root v hadj).elim
          | @cons u _ q e =>
            have huv : u = v := huniq u e.down
            rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_cons,
              List.concat_eq_append, List.dropLast_concat, List.mem_append]
            exact .inl (huv ▸ @Quiver.Path.end_mem_vertices N.V ⟨N.digraph.AdjHom⟩ _ _ q)
    exact fun v ↦ hind _ v rfl
  · intro hvis u hu
    obtain ⟨x, hx⟩ := hvis u
    have hux : N.ReachLe (N.leaf x) u := hx.reachLe_leaf
    have hne : u ≠ N.leaf x := fun h ↦ hu ⟨x, h.symm⟩
    have htr : TransGen N.digraph.Adj u (N.leaf x) := by
      rcases reflTransGen_iff_eq_or_transGen.mp hux with heq | htr
      · exact (hne heq.symm).elim
      · exact htr
    obtain ⟨w₀, huw₀, hw₀x⟩ := TransGen.head'_iff.mp htr
    let S : Set N.V := {w : N.V | N.digraph.Adj u w ∧ N.ReachLe (N.leaf x) w}
    have : IsTrans N.V (TransGen N.digraph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
    have : Std.Irrefl (TransGen N.digraph.Adj) := ⟨N.isAcyclic⟩
    obtain ⟨w, hwS, hmin⟩ :=
      (Finite.wellFounded_of_trans_of_irrefl (TransGen N.digraph.Adj)).has_min S ⟨w₀, huw₀, hw₀x⟩
    refine ⟨w, hwS.1, fun p hpw ↦ ?_⟩
    by_contra hpu
    have hnup : ¬ N.ReachLe p u := by
      intro hup
      have htr_up : TransGen N.digraph.Adj u p := by
        rcases reflTransGen_iff_eq_or_transGen.mp hup with heq | htr
        · exact (hpu heq).elim
        · exact htr
      obtain ⟨w', huw', hw'p⟩ := TransGen.head'_iff.mp htr_up
      have hw'w : ReflTransGen N.digraph.Adj w' w := hw'p.tail hpw
      have hw'S : w' ∈ S := ⟨huw', hwS.2.trans (reachLe_iff.mpr hw'w)⟩
      exact hmin w' hw'S (TransGen.tail' hw'p hpw)
    obtain ⟨q₁⟩ := reachLe_iff_nonempty_arrowWalk.mp (N.reachLe_root p)
    have huq₁ : u ∉ q₁.vertices := by
      intro hmem
      obtain ⟨_, r, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ N.root p q₁ u hmem
      exact hnup (reachLe_iff_nonempty_arrowWalk.mpr ⟨r⟩)
    obtain ⟨q₂⟩ := reachLe_iff_nonempty_arrowWalk.mp hwS.2
    have huq₂ : u ∉ q₂.vertices := by
      intro hmem
      obtain ⟨r, _, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ w (N.leaf x) q₂ u hmem
      have hwu : ReflTransGen N.digraph.Adj w u :=
        Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r⟩
      exact N.isAcyclic.isLoopless.ne_of_adj hwS.1
        (N.isAcyclic.eq_of_reflTransGen (.single hwS.1) hwu)
    let q : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x) :=
      (q₁.cons ⟨hpw⟩).comp q₂
    have huq : u ∈ q.vertices := hx.mem_vertices q
    rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_concat, List.mem_append] at huq
    exact huq.elim huq₁ huq₂

/-- Every vertex of a tree-child network is visible. -/
theorem IsTreeChild.isVisible {N : PhylogeneticNetwork X} (h : N.IsTreeChild) (v : N.V) :
    N.IsVisible v :=
  isTreeChild_iff_forall_isVisible.mp h v

/-- A phylogenetic network is normal if and only if it is shortcut-free and every vertex is
visible. -/
theorem isNormal_iff_isShortcutFree_and_forall_isVisible {N : PhylogeneticNetwork X} :
    N.IsNormal ↔ N.IsShortcutFree ∧ ∀ v : N.V, N.IsVisible v := by
  rw [isNormal_iff, isTreeChild_iff_forall_isVisible, and_comm]

/-- Every tree-child phylogenetic network satisfies the path-comparability condition (PCC). -/
theorem IsTreeChild.satisfiesPCC {N : PhylogeneticNetwork X} (h : N.IsTreeChild) :
    N.SatisfiesPCC := by
  have hsub : ∀ {u v : N.V}, N.cluster u ⊆ N.cluster v → N.AreComparable u v := by
    intro u v huv
    obtain ⟨x, hx⟩ := h.isVisible u
    have hxv : N.ReachLe (N.leaf x) v := mem_cluster.mp (huv hx.mem_cluster)
    obtain ⟨p₁⟩ := reachLe_iff_nonempty_arrowWalk.mp (N.reachLe_root v)
    obtain ⟨p₂⟩ := reachLe_iff_nonempty_arrowWalk.mp hxv
    have hu : u ∈ (p₁.comp p₂).vertices := hx.mem_vertices (p₁.comp p₂)
    rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append] at hu
    rcases hu with hu₁ | hu₂
    · have hu₁' : u ∈ p₁.vertices := List.dropLast_subset _ hu₁
      obtain ⟨_, q, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ N.root v p₁ u hu₁'
      exact .inr (reachLe_iff_nonempty_arrowWalk.mpr ⟨q⟩)
    · obtain ⟨q, _, -⟩ :=
        @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ v (N.leaf x) p₂ u hu₂
      exact .inl (reachLe_iff_nonempty_arrowWalk.mpr ⟨q⟩)
  intro u v
  exact ⟨AreComparable.cluster_subset_or_subset, fun hor ↦ hor.elim hsub fun hvu ↦ (hsub hvu).symm⟩

/-- Every normal phylogenetic network is semi-regular. -/
theorem IsNormal.isSemiRegular {N : PhylogeneticNetwork X} (h : N.IsNormal) : N.IsSemiRegular :=
  ⟨h.isShortcutFree, h.isTreeChild.satisfiesPCC⟩

end ShortcutsAndVisibility

/-! ### 2. Isomorphism invariance -/

section IsoInvariance

variable {X : Type u} [Fintype X]

/-- A network isomorphism preserves and reflects `ReachLe`. -/
theorem Iso.reachLe_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {u v : N.V} :
    N'.ReachLe (ψ u) (ψ v) ↔ N.ReachLe u v := by
  rw [PhylogeneticNetwork.reachLe_iff, PhylogeneticNetwork.reachLe_iff]
  constructor
  · intro h
    have hmap : ∀ {x y : N'.V}, ReflTransGen N'.digraph.Adj x y →
        ReflTransGen N.digraph.Adj (Iso.symm ψ x) (Iso.symm ψ y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail ((Iso.symm ψ).map_rel_iff.mpr hadj)
    simpa only [Iso.symm_apply_apply] using hmap h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (ψ.map_rel_iff.mpr hadj)

/-- A network isomorphism preserves and reflects `AreComparable`. -/
theorem Iso.areComparable_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {u v : N.V} :
    N'.AreComparable (ψ u) (ψ v) ↔ N.AreComparable u v := by
  simp only [PhylogeneticNetwork.areComparable_iff, ψ.reachLe_iff]

/-- A network isomorphism preserves vertex clusters identically. -/
theorem Iso.cluster_eq {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (v : N.V) :
    N'.cluster (ψ v) = N.cluster v := by
  ext x
  simp only [mem_cluster, ← ψ.apply_leaf x, ψ.reachLe_iff]

/-- Isomorphic phylogenetic networks have identical clustering systems. -/
theorem Iso.clusteringSystem_eq {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.clusteringSystem = N.clusteringSystem := by
  ext C
  simp only [mem_clusteringSystem]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := ψ.surjective w
    exact ⟨v, (ψ.cluster_eq v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨ψ v, ψ.cluster_eq v⟩

/-- A network isomorphism preserves and reflects shortcut arcs. -/
theorem Iso.isShortcut_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {u v : N.V} :
    N'.IsShortcut (ψ u) (ψ v) ↔ N.IsShortcut u v := by
  simp only [isShortcut_iff_exists_intermediate, ψ.map_rel_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨w', hw'u, hw'v, hw'u_le, hvw'_le⟩
    obtain ⟨w, rfl⟩ := ψ.surjective w'
    exact ⟨w, fun h ↦ hw'u (congrArg ψ h), fun h ↦ hw'v (congrArg ψ h),
      ψ.reachLe_iff.mp hw'u_le, ψ.reachLe_iff.mp hvw'_le⟩
  · rintro ⟨w, hwu, hwv, hwu_le, hvw_le⟩
    exact ⟨ψ w, ψ.injective.ne hwu, ψ.injective.ne hwv,
      ψ.reachLe_iff.mpr hwu_le, ψ.reachLe_iff.mpr hvw_le⟩

/-- A network isomorphism preserves and reflects shortcut-freeness. -/
theorem Iso.isShortcutFree_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsShortcutFree ↔ N.IsShortcutFree := by
  simp only [PhylogeneticNetwork.isShortcutFree_iff]
  constructor
  · intro h u v
    exact (ψ.isShortcut_iff.not).mp (h (ψ u) (ψ v))
  · intro h u' v'
    obtain ⟨u, rfl⟩ := ψ.surjective u'
    obtain ⟨v, rfl⟩ := ψ.surjective v'
    exact (ψ.isShortcut_iff.not).mpr (h u v)

/-- A network isomorphism preserves and reflects the tree-child relation `IsTreeChildOf`. -/
theorem Iso.isTreeChildOf_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {u v : N.V} :
    N'.IsTreeChildOf (ψ u) (ψ v) ↔ N.IsTreeChildOf u v := by
  simp only [PhylogeneticNetwork.isTreeChildOf_iff, ψ.map_rel_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hwv ↦ ?_, fun h w' hw'v ↦ ?_⟩
  · exact ψ.injective (h (ψ w) (ψ.map_rel_iff.mpr hwv))
  · obtain ⟨w, rfl⟩ := ψ.surjective w'
    exact congrArg ψ (h w (ψ.map_rel_iff.mp hw'v))

/-- A network isomorphism preserves and reflects the tree-child property. -/
theorem Iso.isTreeChild_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsTreeChild ↔ N.IsTreeChild := by
  have hleaf : ∀ v : N.V, ψ v ∈ Set.range N'.leaf ↔ v ∈ Set.range N.leaf := by
    intro v
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ψ.injective (hx.symm.trans (ψ.apply_leaf x).symm)).symm⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (ψ.apply_leaf x).symm.trans (congrArg ψ hx)⟩⟩
  simp only [PhylogeneticNetwork.isTreeChild_iff]
  constructor
  · intro h u hu
    obtain ⟨v', hv'⟩ := h (ψ u) ((hleaf u).not.mpr hu)
    obtain ⟨v, rfl⟩ := ψ.surjective v'
    exact ⟨v, ψ.isTreeChildOf_iff.mp hv'⟩
  · intro h u' hu'
    obtain ⟨u, rfl⟩ := ψ.surjective u'
    obtain ⟨v, hv⟩ := h u ((hleaf u).not.mp hu')
    exact ⟨ψ v, ψ.isTreeChildOf_iff.mpr hv⟩

/-- A network isomorphism preserves and reflects normality. -/
theorem Iso.isNormal_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsNormal ↔ N.IsNormal := by
  rw [PhylogeneticNetwork.isNormal_iff, PhylogeneticNetwork.isNormal_iff,
    ψ.isTreeChild_iff, ψ.isShortcutFree_iff]

private lemma mapArrowWalk_mem_vertices_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N')
    {s t v : N.V} {s' t' : N'.V} (hs : (ψ.toRelIso : N.V → N'.V) s = s')
    (ht : (ψ.toRelIso : N.V → N'.V) t = t')
    (p : TauCeti.ArrowWalk N.digraph.AdjHom s t) :
    ψ v ∈ (hs ▸ ht ▸
        Digraph.Hom.mapArrowWalk ψ.toRelIso.toRelEmbedding.toRelHom p).vertices ↔
      v ∈ p.vertices := by
  subst hs
  subst ht
  rw [Digraph.Hom.vertices_mapArrowWalk, List.mem_map]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ (ψ.injective heq) ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- A network isomorphism preserves and reflects visibility witnesses. -/
theorem Iso.isVisibleWitness_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {v : N.V}
    {x : X} : N'.IsVisibleWitness (ψ v) x ↔ N.IsVisibleWitness v x := by
  constructor
  · intro h p _
    let q : TauCeti.ArrowWalk N'.digraph.AdjHom N'.root (N'.leaf x) :=
      ψ.map_root ▸ ψ.apply_leaf x ▸
        Digraph.Hom.mapArrowWalk ψ.toRelIso.toRelEmbedding.toRelHom p
    have hq : ψ v ∈ q.vertices := h q (N'.isAcyclic.isPath_arrowWalk q)
    exact (mapArrowWalk_mem_vertices_iff ψ ψ.map_root (ψ.apply_leaf x) p).mp hq
  · intro h p _
    let q : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x) :=
      (Iso.symm ψ).map_root ▸ (Iso.symm ψ).apply_leaf x ▸
        Digraph.Hom.mapArrowWalk (Iso.symm ψ).toRelIso.toRelEmbedding.toRelHom p
    have hq : v ∈ q.vertices := h q (N.isAcyclic.isPath_arrowWalk q)
    have hmem : Iso.symm ψ (ψ v) ∈ q.vertices := by simpa only [Iso.symm_apply_apply] using hq
    exact (mapArrowWalk_mem_vertices_iff (Iso.symm ψ) (Iso.symm ψ).map_root
      ((Iso.symm ψ).apply_leaf x) p).mp hmem

/-- A network isomorphism preserves and reflects vertex visibility. -/
theorem Iso.isVisible_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {v : N.V} :
    N'.IsVisible (ψ v) ↔ N.IsVisible v := by
  simp only [PhylogeneticNetwork.isVisible_iff, ψ.isVisibleWitness_iff]

/-- Network isomorphisms preserve and reflect the path-comparability condition (PCC). -/
theorem Iso.satisfiesPCC_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.SatisfiesPCC ↔ N.SatisfiesPCC := by
  simp only [PhylogeneticNetwork.satisfiesPCC_iff]
  constructor
  · intro h u v
    simpa only [ψ.areComparable_iff, ψ.cluster_eq] using h (ψ u) (ψ v)
  · intro h u' v'
    obtain ⟨u, rfl⟩ := ψ.surjective u'
    obtain ⟨v, rfl⟩ := ψ.surjective v'
    simpa only [ψ.areComparable_iff, ψ.cluster_eq] using h u v

/-- Network isomorphisms preserve and reflect semi-regularity. -/
theorem Iso.isSemiRegular_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsSemiRegular ↔ N.IsSemiRegular := by
  rw [PhylogeneticNetwork.isSemiRegular_iff, PhylogeneticNetwork.isSemiRegular_iff,
    ψ.isShortcutFree_iff, ψ.satisfiesPCC_iff]

/-- Network isomorphisms preserve vertex outdegrees. -/
theorem Iso.outDegree_eq {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (v : N.V) :
    N'.digraph.outDegree (ψ v) = N.digraph.outDegree v :=
  Digraph.Iso.outDegree_eq ψ.toRelIso v

/-- Network isomorphisms preserve vertex indegrees. -/
theorem Iso.inDegree_eq {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (v : N.V) :
    N'.digraph.inDegree (ψ v) = N.digraph.inDegree v :=
  Digraph.Iso.inDegree_eq ψ.toRelIso v

/-- Network isomorphisms preserve and reflect `IsPhylogenetic`. -/
theorem Iso.isPhylogenetic_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsPhylogenetic ↔ N.IsPhylogenetic := by
  simp only [PhylogeneticNetwork.isPhylogenetic_iff]
  constructor
  · intro h v hv
    exact h (ψ v) (by rwa [ψ.outDegree_eq, ψ.inDegree_eq])
  · intro h w hw
    obtain ⟨v, rfl⟩ := ψ.surjective w
    exact h v (by rwa [← ψ.outDegree_eq, ← ψ.inDegree_eq])

/-- Network isomorphisms preserve and reflect `IsStrongPhylogenetic`. -/
theorem Iso.isStrongPhylogenetic_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsStrongPhylogenetic ↔ N.IsStrongPhylogenetic := by
  simp only [PhylogeneticNetwork.isStrongPhylogenetic_iff]
  constructor
  · intro h v
    simpa only [ψ.outDegree_eq] using h (ψ v)
  · intro h w
    obtain ⟨v, rfl⟩ := ψ.surjective w
    simpa only [ψ.outDegree_eq] using h v

/-- Network isomorphisms preserve and reflect `IsSeparated`. -/
theorem Iso.isSeparated_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.IsSeparated ↔ N.IsSeparated := by
  simp only [PhylogeneticNetwork.isSeparated_iff]
  constructor
  · intro h v hv
    simpa only [ψ.outDegree_eq] using h (ψ v) (by rwa [ψ.inDegree_eq])
  · intro h w hw
    obtain ⟨v, rfl⟩ := ψ.surjective w
    simpa only [ψ.outDegree_eq] using h v (by rwa [← ψ.inDegree_eq])

/-- Network isomorphisms preserve and reflect reticulation vertices. -/
theorem Iso.isReticulation_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {v : N.V} :
    N'.IsReticulation (ψ v) ↔ N.IsReticulation v := by
  simp only [PhylogeneticNetwork.isReticulation_iff, ψ.inDegree_eq]

/-- Network isomorphisms preserve `reticulationCount`. -/
theorem Iso.reticulationCount_eq {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    N'.reticulationCount = N.reticulationCount := by
  classical
  symm
  simp only [reticulationCount_def]
  refine Finset.card_bij (fun v _ ↦ ψ v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ψ.isReticulation_iff.mpr hv
  · intro _ _ _ _ h
    exact ψ.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨v, rfl⟩ := ψ.surjective w
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ψ.isReticulation_iff.mp hw⟩, rfl⟩

end IsoInvariance

/-! ### 3. Concrete benchmark witnesses -/

section Witnesses

/-- A 3-vertex binary cherry network on `Fin 2` (`0 → 1`, `0 → 2`, leaves `1` and `2`). -/
abbrev cherryNetworkFinTwo : PhylogeneticNetwork (Fin 2) where
  V := Fin 3
  digraph := Digraph.outStarFinThree
  isAcyclic := Digraph.isOutForest_outStarFinThree.isAcyclic
  existsUnique_root := by
    refine ⟨0, fun u hu ↦ by simp at hu, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (hv 0 (by simp)).elim
    · exact (hv 0 (by simp)).elim
  leaf := ⟨Fin.succ, Fin.succ_injective 2⟩
  range_leaf := by
    ext v
    simp only [Set.mem_range, Digraph.mem_leafSet_iff, Digraph.isSink_iff,
      Digraph.outStarFinThree_adj]
    fin_cases v
    · exact ⟨fun ⟨x, hx⟩ ↦ absurd hx (Fin.succ_ne_zero x), fun h ↦ (h 1 (.inl ⟨rfl, rfl⟩)).elim⟩
    · exact ⟨fun _ _ h ↦ by rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide),
        fun _ ↦ ⟨0, rfl⟩⟩
    · exact ⟨fun _ _ h ↦ by rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide),
        fun _ ↦ ⟨1, rfl⟩⟩

/-- `cherryNetworkFinTwo` is a normal phylogenetic network. -/
theorem isNormal_cherryNetworkFinTwo : cherryNetworkFinTwo.IsNormal := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · fin_cases u
    · refine ⟨1, by simp, fun w hw ↦ ?_⟩
      simp only [Digraph.outStarFinThree_adj] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, h12⟩
      · rfl
      · exact absurd h12 (by decide)
    · exact (hu ⟨0, rfl⟩).elim
    · exact (hu ⟨1, rfl⟩).elim
  · rw [isShortcutFree_iff_forall_adj_reachLe]
    intro u v w hadj hvw hwu
    simp only [Digraph.outStarFinThree_adj] at hadj
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hvw with
      | refl => exact .inr rfl
      | @tail a _ hwa ha1 =>
        simp only [Digraph.outStarFinThree_adj] at ha1
        rcases ha1 with ⟨rfl, -⟩ | ⟨rfl, h12⟩
        · exact .inl (cherryNetworkFinTwo.isAcyclic.eq_of_reflTransGen hwu hwa).symm
        · exact absurd h12 (by decide)
    · cases hvw with
      | refl => exact .inr rfl
      | @tail a _ hwa ha2 =>
        simp only [Digraph.outStarFinThree_adj] at ha2
        rcases ha2 with ⟨rfl, h21⟩ | ⟨rfl, -⟩
        · exact absurd h21 (by decide)
        · exact .inl (cherryNetworkFinTwo.isAcyclic.eq_of_reflTransGen hwu hwa).symm

/-- `cherryNetworkFinTwo` is strong-phylogenetic, separated, and has zero reticulations. -/
theorem cherryNetworkFinTwo_properties :
    cherryNetworkFinTwo.IsStrongPhylogenetic ∧
      cherryNetworkFinTwo.IsSeparated ∧
      cherryNetworkFinTwo.reticulationCount = 0 := by
  have hsp : cherryNetworkFinTwo.IsStrongPhylogenetic := by
    rw [isStrongPhylogenetic_iff]
    intro v hdeg
    let hdec : DecidableRel cherryNetworkFinTwo.digraph.Adj :=
      fun a b ↦ decidable_of_iff _ (Digraph.outStarFinThree_adj a b).symm
    rw [@Digraph.outDegree_eq_card_filter _ _ _ hdec] at hdeg
    fin_cases v <;> exact absurd hdeg (by decide)
  have hin : ∀ v : Fin 3, Digraph.outStarFinThree.inDegree v ≤ 1 := fun v ↦
    Digraph.isOutForest_outStarFinThree.inDegree_le_one v
  have hsep : cherryNetworkFinTwo.IsSeparated := fun v hv ↦
    absurd (hin v) (Nat.not_le_of_lt hv)
  have hret : cherryNetworkFinTwo.reticulationCount = 0 := by
    rw [reticulationCount_eq_ncard]
    have hset : {v : cherryNetworkFinTwo.V | cherryNetworkFinTwo.IsReticulation v} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isReticulation_iff]
      exact Nat.not_lt_of_le (hin v)
    rw [hset, Set.ncard_empty]
  exact ⟨hsp, hsep, hret⟩

/-- A 4-vertex tree-child network with a shortcut on `Fin 2` (`0 → 1`, `0 → 2`, `1 → 2`, `1 → 3`,
leaves `2` and `3`). -/
abbrev treeChildWithShortcutNetwork : PhylogeneticNetwork (Fin 2) where
  V := Fin 4
  digraph :=
    ⟨fun u v : Fin 4 ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 2 ∨ v = 3))⟩
  isAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp at h ⊢⟩
  existsUnique_root := by
    refine ⟨0, fun u hu ↦ by simp at hu, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (hv 0 (by simp)).elim
    · exact (hv 0 (by simp)).elim
    · exact (hv 1 (by simp)).elim
  leaf := ⟨Fin.natAdd 2, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
  range_leaf := by
    ext v
    simp only [Set.mem_range, Digraph.mem_leafSet_iff, Digraph.isSink_iff]
    fin_cases v
    · exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> exact absurd hx (by decide),
        fun h ↦ (h 1 (by simp)).elim⟩
    · exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> exact absurd hx (by decide),
        fun h ↦ (h 2 (by simp)).elim⟩
    · exact ⟨fun _ w hw ↦ by simp at hw, fun _ ↦ ⟨0, rfl⟩⟩
    · exact ⟨fun _ w hw ↦ by simp at hw, fun _ ↦ ⟨1, rfl⟩⟩

/-- `treeChildWithShortcutNetwork` is tree-child and strong-phylogenetic, yet contains the shortcut
`(0, 2)` and is therefore neither shortcut-free nor normal. -/
theorem treeChildWithShortcutNetwork_properties :
    treeChildWithShortcutNetwork.IsTreeChild ∧
      treeChildWithShortcutNetwork.IsStrongPhylogenetic ∧
      ¬ treeChildWithShortcutNetwork.IsShortcutFree ∧
      ¬ treeChildWithShortcutNetwork.IsNormal := by
  have htc : treeChildWithShortcutNetwork.IsTreeChild := by
    intro u hu
    fin_cases u
    · refine ⟨1, by simp, fun w hw ↦ ?_⟩
      rcases hw with ⟨rfl, -⟩ | ⟨h1, h⟩
      · rfl
      · simp only [Fin.reduceEq, or_self] at h
    · refine ⟨3, by simp, fun w hw ↦ ?_⟩
      rcases hw with ⟨-, h⟩ | ⟨rfl, -⟩
      · simp only [Fin.reduceEq, or_self] at h
      · rfl
    · exact (hu ⟨0, rfl⟩).elim
    · exact (hu ⟨1, rfl⟩).elim
  have hsp : treeChildWithShortcutNetwork.IsStrongPhylogenetic := by
    rw [isStrongPhylogenetic_iff]
    intro v hdeg
    let hdec : DecidableRel treeChildWithShortcutNetwork.digraph.Adj :=
      fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ _) ∨ _))
    rw [@Digraph.outDegree_eq_card_filter _ _ _ hdec] at hdeg
    fin_cases v <;> exact absurd hdeg (by decide)
  have hnot_sf : ¬ treeChildWithShortcutNetwork.IsShortcutFree := by
    intro hsf
    have hadj : treeChildWithShortcutNetwork.digraph.Adj 0 2 := by simp
    have h21 : treeChildWithShortcutNetwork.ReachLe 2 1 := ReachLe.of_adj (by simp)
    have h10 : treeChildWithShortcutNetwork.ReachLe 1 0 := ReachLe.of_adj (by simp)
    rcases hsf.eq_or_eq_of_adj_of_reachLe hadj h21 h10 with h | h <;> exact absurd h (by decide)
  exact ⟨htc, hsp, hnot_sf, fun hn ↦ hnot_sf hn.isShortcutFree⟩

/-- A 4-vertex diamond network on `Fin 1` (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`, leaf `3`). -/
abbrev diamondNetwork : PhylogeneticNetwork (Fin 1) where
  V := Fin 4
  digraph := ⟨fun u v : Fin 4 ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩
  isAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp at h ⊢⟩
  existsUnique_root := by
    refine ⟨0, fun u hu ↦ by simp at hu, fun v hv ↦ ?_⟩
    fin_cases v
    · rfl
    · exact (hv 0 (by simp)).elim
    · exact (hv 0 (by simp)).elim
    · exact (hv 1 (by simp)).elim
  leaf := ⟨fun _ ↦ 3, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  range_leaf := by
    ext v
    simp only [Set.mem_range, Digraph.mem_leafSet_iff, Digraph.isSink_iff]
    fin_cases v
    · exact ⟨fun ⟨x, h⟩ ↦ by fin_cases x; exact absurd h (by decide), fun h ↦ (h 1 (by simp)).elim⟩
    · exact ⟨fun ⟨x, h⟩ ↦ by fin_cases x; exact absurd h (by decide), fun h ↦ (h 3 (by simp)).elim⟩
    · exact ⟨fun ⟨x, h⟩ ↦ by fin_cases x; exact absurd h (by decide), fun h ↦ (h 3 (by simp)).elim⟩
    · exact ⟨fun _ w hw ↦ by simp at hw, fun _ ↦ ⟨0, rfl⟩⟩

private lemma diamond_reachLe_iff (u v : Fin 4) :
    diamondNetwork.ReachLe v u ↔
      u = v ∨ (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) := by
  rw [reachLe_iff]
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | ⟨rfl, h0⟩ | ⟨h12, rfl⟩
      · rcases hbc with ⟨rfl, h⟩ | ⟨h, rfl⟩
        · exact .inr (.inl ⟨rfl, h.elim .inl fun h2 ↦ .inr (.inl h2)⟩)
        · exact .inr (.inr ⟨h, rfl⟩)
      · rcases h0 with rfl | rfl | rfl
        · rcases hbc with ⟨h0, -⟩ | ⟨-, rfl⟩
          · exact absurd h0 (by decide)
          · exact .inr (.inl ⟨rfl, .inr (.inr rfl)⟩)
        · rcases hbc with ⟨h0, -⟩ | ⟨-, rfl⟩
          · exact absurd h0 (by decide)
          · exact .inr (.inl ⟨rfl, .inr (.inr rfl)⟩)
        · rcases hbc with ⟨h0, -⟩ | ⟨h12, -⟩
          · exact absurd h0 (by decide)
          · simp only [Fin.reduceEq, or_self] at h12
      · rcases hbc with ⟨h0, -⟩ | ⟨h12, -⟩
        · exact absurd h0 (by decide)
        · simp only [Fin.reduceEq, or_self] at h12
  · rintro (rfl | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩)
    · exact .refl
    · exact ReflTransGen.single (by simp)
    · exact ReflTransGen.single (by simp)
    · exact (ReflTransGen.single (b := (1 : Fin 4)) (by simp)).tail (by simp)
    · exact ReflTransGen.single (by simp)
    · exact ReflTransGen.single (by simp)

/-- `diamondNetwork` is shortcut-free, not tree-child, fails PCC, and has `1` reticulation. -/
theorem diamondNetwork_properties :
    diamondNetwork.IsShortcutFree ∧
      ¬ diamondNetwork.IsTreeChild ∧
      ¬ diamondNetwork.SatisfiesPCC ∧
      diamondNetwork.reticulationCount = 1 := by
  have hsf : diamondNetwork.IsShortcutFree := by
    rw [isShortcutFree_iff_forall_adj_reachLe]
    intro u v w hadj hvw hwu
    rw [diamond_reachLe_iff] at hvw
    rw [diamond_reachLe_iff] at hwu
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at hadj hvw hwu <;> decide
  have hnot_tc : ¬ diamondNetwork.IsTreeChild := by
    intro htc
    obtain ⟨v, hv1, huniq⟩ := htc 1 fun ⟨x, h⟩ ↦ by fin_cases x; exact absurd h (by decide)
    have hv3 : v = 3 := by fin_cases v <;> simp at hv1 ; rfl
    subst hv3
    exact absurd (huniq 2 (by simp)) (by decide)
  have hnot_pcc : ¬ diamondNetwork.SatisfiesPCC := by
    intro hpcc
    have hc1 : diamondNetwork.cluster 1 = {0} := by
      ext x; fin_cases x
      simp only [mem_cluster, Finset.mem_singleton, Fin.isValue]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (diamond_reachLe_iff 1 3).mpr (.inr (.inr ⟨.inl rfl, rfl⟩))⟩
    have hc2 : diamondNetwork.cluster 2 = {0} := by
      ext x; fin_cases x
      simp only [mem_cluster, Finset.mem_singleton, Fin.isValue]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (diamond_reachLe_iff 2 3).mpr (.inr (.inr ⟨.inr rfl, rfl⟩))⟩
    have hcomp : diamondNetwork.AreComparable 1 2 :=
      (hpcc 1 2).mpr (.inl (by rw [hc1, hc2]))
    rw [areComparable_iff, diamond_reachLe_iff, diamond_reachLe_iff] at hcomp
    simp at hcomp
  have hret_iff : ∀ v : Fin 4, diamondNetwork.IsReticulation v ↔ v = 3 := by
    intro v
    let hdec : DecidableRel diamondNetwork.digraph.Adj :=
      fun a b ↦ inferInstanceAs (Decidable ((a = 0 ∧ _) ∨ _))
    rw [isReticulation_iff, @Digraph.inDegree_eq_card_filter _ _ _ hdec]
    fin_cases v <;> decide
  have hret : diamondNetwork.reticulationCount = 1 := by
    rw [reticulationCount_eq_ncard]
    have hset : {v : diamondNetwork.V | diamondNetwork.IsReticulation v} = {3} := by
      ext v
      exact hret_iff v
    rw [hset, Set.ncard_singleton]
  exact ⟨hsf, hnot_tc, hnot_pcc, hret⟩

end Witnesses

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
