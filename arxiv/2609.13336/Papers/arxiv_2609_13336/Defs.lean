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

public import PaperLib.Combinatorics.Digraph.OutForest

/-!
# Phylogenetic Network Definitions and Basic API (`arXiv:2609.13336`)

This module defines finite rooted DAG phylogenetic networks (`PhylogeneticNetwork`), reachability,
shortcuts, tree-child and normal networks, vertex visibility, clusters and clustering systems,
leaf-preserving network isomorphisms (`PhylogeneticNetwork.Iso`), semi-regularity, phylogenetic
network classes, and reticulation vertices from Section 2 and Section 4 of Anna Lindeberg and Marc
Hellmuth, *"NOC NOC, who's there? Clustering systems of tree-child and normal networks"*
(`arXiv:2609.13336v1`).

## Main declarations

* `Papers.«arxiv-2609.13336».PhylogeneticNetwork`, `PhylogeneticNetwork.root`,
  `PhylogeneticNetwork.isSource_iff`, `PhylogeneticNetwork.isSink_leaf`,
  `PhylogeneticNetwork.nonempty_ground`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.ReachLe`,
  `PhylogeneticNetwork.reachLe_root`, `PhylogeneticNetwork.exists_leaf_reachLe`,
  `PhylogeneticNetwork.AreComparable`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.IsShortcut`,
  `PhylogeneticNetwork.IsShortcutFree`, `PhylogeneticNetwork.IsTreeChildOf`,
  `PhylogeneticNetwork.IsTreeChild`, `PhylogeneticNetwork.IsNormal`,
  `PhylogeneticNetwork.IsVisibleWitness`, `PhylogeneticNetwork.IsVisible`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.cluster`,
  `PhylogeneticNetwork.clusteringSystem`, `PhylogeneticNetwork.Realizes`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.Iso`,
  `PhylogeneticNetwork.IsIsomorphic`, `PhylogeneticNetwork.isoSetoid`
* `Papers.«arxiv-2609.13336».PhylogeneticNetwork.SatisfiesPCC`,
  `PhylogeneticNetwork.IsSemiRegular`, `PhylogeneticNetwork.IsPhylogenetic`,
  `PhylogeneticNetwork.IsStrongPhylogenetic`, `PhylogeneticNetwork.IsSeparated`,
  `PhylogeneticNetwork.IsReticulation`, `PhylogeneticNetwork.reticulationCount`

## Source correspondence

`main.tex` (`arXiv:2609.13336v1`):

* Section 2 (lines 174–211, 227–233): `PhylogeneticNetwork`, `root`, `ReachLe`, `AreComparable`,
  `IsShortcut`, `IsShortcutFree`, `IsTreeChildOf`, `IsTreeChild`, `IsNormal`, `IsVisibleWitness`,
  `IsVisible`, `cluster`, `clusteringSystem`, `Realizes`, `Iso`, `IsIsomorphic`, `SatisfiesPCC`,
  `IsSemiRegular`.
* Section 4 (lines 506–508) & Section 5 (line 577): `IsPhylogenetic`, `IsStrongPhylogenetic`,
  `IsSeparated`, `IsReticulation`, `reticulationCount`.
-/

@[expose] public section

namespace Papers.arxiv_2609_13336

open Finset Function Relation

universe u

/-- A phylogenetic network `N` on a finite leaf set `X` is a finite directed acyclic graph (DAG)
with a unique root (unique source with no parents) and leaf set (sinks with no children)
identified with `X`. -/
structure PhylogeneticNetwork (X : Type u) [Fintype X] where
  /-- The finite vertex type of the network. -/
  V : Type u
  /-- Finiteness of the vertex type `V`. -/
  [instFintypeV : Fintype V]
  /-- The underlying directed graph on `V`. -/
  digraph : Digraph V
  /-- The underlying directed graph is acyclic (a DAG). -/
  isAcyclic : digraph.IsAcyclic
  /-- The DAG has a unique root (a unique vertex with no parents). -/
  existsUnique_root : ∃! ρ : V, digraph.IsSource ρ
  /-- The canonical embedding of the leaf set `X` into the vertex set `V`. -/
  leaf : X ↪ V
  /-- The image of `leaf` is precisely the set of leaves (vertices with no children) of the DAG. -/
  range_leaf : Set.range leaf = digraph.leafSet

instance {X : Type u} [Fintype X] (N : PhylogeneticNetwork X) : Fintype N.V := N.instFintypeV

namespace PhylogeneticNetwork

section RootAndLeaf

variable {X : Type u} [Fintype X]

/-- The unique root (source vertex) of a phylogenetic network `N`. -/
noncomputable def root (N : PhylogeneticNetwork X) : N.V := N.existsUnique_root.choose

/-- Definitional unfolding of `PhylogeneticNetwork.root`. -/
lemma root_def (N : PhylogeneticNetwork X) : N.root = N.existsUnique_root.choose := rfl

/-- The root of `N` is a source (has no incoming arcs). -/
theorem isSource_root (N : PhylogeneticNetwork X) : N.digraph.IsSource N.root :=
  N.existsUnique_root.choose_spec.1

/-- Any source vertex of `N` equals `N.root`. -/
theorem eq_root_of_isSource (N : PhylogeneticNetwork X) {v : N.V} (h : N.digraph.IsSource v) :
    v = N.root :=
  N.existsUnique_root.choose_spec.2 v h

/-- A vertex `v` is a source of `N.digraph` if and only if `v = N.root`. -/
@[simp] theorem isSource_iff (N : PhylogeneticNetwork X) {v : N.V} :
    N.digraph.IsSource v ↔ v = N.root :=
  ⟨N.eq_root_of_isSource, fun h ↦ h ▸ N.isSource_root⟩

/-- Every leaf label `x : X` maps to a sink (leaf) of `N.digraph`. -/
theorem isSink_leaf (N : PhylogeneticNetwork X) (x : X) : N.digraph.IsSink (N.leaf x) := by
  rw [← Digraph.mem_leafSet_iff, ← N.range_leaf]
  exact Set.mem_range_self x

/-- A vertex is a sink of `N.digraph` if and only if it lies in `Set.range N.leaf`. -/
theorem isSink_iff_mem_range_leaf (N : PhylogeneticNetwork X) {v : N.V} :
    N.digraph.IsSink v ↔ v ∈ Set.range N.leaf := by
  rw [← Digraph.mem_leafSet_iff, ← N.range_leaf]

/-- A vertex is a sink of `N.digraph` if and only if it is `N.leaf x` for some `x : X`. -/
theorem isSink_iff_exists_leaf (N : PhylogeneticNetwork X) {v : N.V} :
    N.digraph.IsSink v ↔ ∃ x : X, N.leaf x = v :=
  N.isSink_iff_mem_range_leaf.trans Set.mem_range

/-- The vertex type of any phylogenetic network is nonempty (witnessed by `N.root`). -/
theorem nonempty_vertex (N : PhylogeneticNetwork X) : Nonempty N.V := ⟨N.root⟩

/-- The ground leaf type `X` of any phylogenetic network is nonempty. -/
theorem nonempty_ground (N : PhylogeneticNetwork X) : Nonempty X := by
  have : Nonempty N.V := N.nonempty_vertex
  obtain ⟨v, hv⟩ := N.isAcyclic.exists_isSink
  obtain ⟨x, -⟩ := N.isSink_iff_exists_leaf.mp hv
  exact ⟨x⟩

end RootAndLeaf

section Reachability

variable {X : Type u} [Fintype X]

/-- The ancestor-descendant reachability partial order on `N`: `N.ReachLe u v` ($u \preceq_N v$)
holds when there is a directed walk in `N.digraph` from `v` to `u`. -/
def ReachLe (N : PhylogeneticNetwork X) (u v : N.V) : Prop :=
  Relation.ReflTransGen N.digraph.Adj v u

/-- Definitional unfolding of `PhylogeneticNetwork.ReachLe`. -/
lemma reachLe_def (N : PhylogeneticNetwork X) (u v : N.V) :
    N.ReachLe u v = Relation.ReflTransGen N.digraph.Adj v u := rfl

/-- Characterization of `PhylogeneticNetwork.ReachLe` via `Relation.ReflTransGen`. -/
@[grind =] theorem reachLe_iff {N : PhylogeneticNetwork X} {u v : N.V} :
    N.ReachLe u v ↔ Relation.ReflTransGen N.digraph.Adj v u := .rfl

/-- Reflexivity of `PhylogeneticNetwork.ReachLe`. -/
@[simp] theorem reachLe_refl (N : PhylogeneticNetwork X) (u : N.V) : N.ReachLe u u :=
  Relation.ReflTransGen.refl

/-- Transitivity of `PhylogeneticNetwork.ReachLe`. -/
theorem ReachLe.trans {N : PhylogeneticNetwork X} {u v w : N.V} (huv : N.ReachLe u v)
    (hvw : N.ReachLe v w) : N.ReachLe u w :=
  Relation.ReflTransGen.trans hvw huv

/-- Antisymmetry of `PhylogeneticNetwork.ReachLe`, from acyclicity of `N.digraph`. -/
theorem ReachLe.antisymm {N : PhylogeneticNetwork X} {u v : N.V} (huv : N.ReachLe u v)
    (hvu : N.ReachLe v u) : u = v :=
  N.isAcyclic.eq_of_reflTransGen hvu huv

/-- Every directed arc `(v, u)` gives `N.ReachLe u v`. -/
theorem ReachLe.of_adj {N : PhylogeneticNetwork X} {v u : N.V} (h : N.digraph.Adj v u) :
    N.ReachLe u v :=
  Relation.ReflTransGen.single h

/-- `N.ReachLe u v` holds if and only if there is a directed walk from `v` to `u`. -/
theorem reachLe_iff_nonempty_arrowWalk {N : PhylogeneticNetwork X} {u v : N.V} :
    N.ReachLe u v ↔ Nonempty (TauCeti.ArrowWalk N.digraph.AdjHom v u) :=
  Digraph.nonempty_arrowWalk_iff_reflTransGen.symm

/-- Every vertex `v` is reachable from the unique root `N.root`, i.e., `N.ReachLe v N.root`. -/
theorem reachLe_root (N : PhylogeneticNetwork X) (v : N.V) : N.ReachLe v N.root := by
  obtain ⟨r, hr, hrv⟩ := N.isAcyclic.exists_isSource_reflTransGen v
  rw [N.eq_root_of_isSource hr] at hrv
  exact hrv

/-- Only `N.root` can lie above `N.root` in the reachability order. -/
theorem eq_root_of_root_reachLe (N : PhylogeneticNetwork X) {v : N.V} (h : N.ReachLe N.root v) :
    v = N.root :=
  N.isSource_root.eq_of_reflTransGen h

/-- Every vertex `v` reaches at least one leaf `N.leaf x`. -/
theorem exists_leaf_reachLe (N : PhylogeneticNetwork X) (v : N.V) :
    ∃ x : X, N.ReachLe (N.leaf x) v := by
  obtain ⟨l, hl, hvl⟩ := N.isAcyclic.exists_isSink_reflTransGen v
  obtain ⟨x, rfl⟩ := N.isSink_iff_exists_leaf.mp hl
  exact ⟨x, hvl⟩

/-- Leaves are minimal in `N.ReachLe`: any vertex reachable from `N.leaf x` equals `N.leaf x`. -/
theorem eq_leaf_of_reachLe_leaf (N : PhylogeneticNetwork X) {v : N.V} {x : X}
    (h : N.ReachLe v (N.leaf x)) : v = N.leaf x :=
  (N.isSink_leaf x).eq_of_reflTransGen h

/-- `N.ReachLe v (N.leaf x)` holds if and only if `v = N.leaf x`. -/
@[simp] theorem reachLe_leaf_iff (N : PhylogeneticNetwork X) {v : N.V} {x : X} :
    N.ReachLe v (N.leaf x) ↔ v = N.leaf x :=
  ⟨N.eq_leaf_of_reachLe_leaf, fun h ↦ h ▸ N.reachLe_refl _⟩

/-- Two vertices `u` and `v` are comparable in `N` if `N.ReachLe u v` or `N.ReachLe v u`. -/
def AreComparable (N : PhylogeneticNetwork X) (u v : N.V) : Prop :=
  N.ReachLe u v ∨ N.ReachLe v u

/-- Definitional unfolding of `PhylogeneticNetwork.AreComparable`. -/
lemma areComparable_def (N : PhylogeneticNetwork X) (u v : N.V) :
    N.AreComparable u v = (N.ReachLe u v ∨ N.ReachLe v u) := rfl

/-- Characterization of `PhylogeneticNetwork.AreComparable`. -/
@[grind =] theorem areComparable_iff {N : PhylogeneticNetwork X} {u v : N.V} :
    N.AreComparable u v ↔ N.ReachLe u v ∨ N.ReachLe v u := .rfl

/-- Symmetry of comparability. -/
theorem AreComparable.symm {N : PhylogeneticNetwork X} {u v : N.V} (h : N.AreComparable u v) :
    N.AreComparable v u :=
  Or.symm h

/-- Every vertex is comparable to itself. -/
@[simp] theorem areComparable_self (N : PhylogeneticNetwork X) (u : N.V) :
    N.AreComparable u u :=
  .inl (N.reachLe_refl u)

end Reachability

section NetworkPredicates

variable {X : Type u} [Fintype X]

/-- An arc `(u, v)` is a shortcut in `N` if there is a directed path from `u` to `v` that does
not traverse the arc `(u, v)`. -/
def IsShortcut (N : PhylogeneticNetwork X) (u v : N.V) : Prop :=
  N.digraph.Adj u v ∧
    ∃ p : TauCeti.ArrowWalk N.digraph.AdjHom u v, p.IsPath ∧
      ∀ (h : N.digraph.Adj u v),
        (⟨u, v, ⟨h⟩⟩ : Σ x y : N.V, N.digraph.AdjHom x y) ∉ p.arrows

/-- Definitional unfolding of `PhylogeneticNetwork.IsShortcut`. -/
lemma isShortcut_def (N : PhylogeneticNetwork X) (u v : N.V) :
    N.IsShortcut u v =
      (N.digraph.Adj u v ∧
        ∃ p : TauCeti.ArrowWalk N.digraph.AdjHom u v, p.IsPath ∧
          ∀ (h : N.digraph.Adj u v),
            (⟨u, v, ⟨h⟩⟩ : Σ x y : N.V, N.digraph.AdjHom x y) ∉ p.arrows) := rfl

/-- Characterization of `PhylogeneticNetwork.IsShortcut`. -/
@[grind =] theorem isShortcut_iff {N : PhylogeneticNetwork X} {u v : N.V} :
    N.IsShortcut u v ↔
      N.digraph.Adj u v ∧
        ∃ p : TauCeti.ArrowWalk N.digraph.AdjHom u v, p.IsPath ∧
          ∀ (h : N.digraph.Adj u v),
            (⟨u, v, ⟨h⟩⟩ : Σ x y : N.V, N.digraph.AdjHom x y) ∉ p.arrows := .rfl

/-- A phylogenetic network is shortcut-free if none of its arcs is a shortcut. -/
def IsShortcutFree (N : PhylogeneticNetwork X) : Prop := ∀ u v : N.V, ¬ N.IsShortcut u v

/-- Definitional unfolding of `PhylogeneticNetwork.IsShortcutFree`. -/
lemma isShortcutFree_def (N : PhylogeneticNetwork X) :
    N.IsShortcutFree = ∀ u v : N.V, ¬ N.IsShortcut u v := rfl

/-- Characterization of `PhylogeneticNetwork.IsShortcutFree`. -/
@[grind =] theorem isShortcutFree_iff {N : PhylogeneticNetwork X} :
    N.IsShortcutFree ↔ ∀ u v : N.V, ¬ N.IsShortcut u v := .rfl

/-- Vertex `v` is a tree-child of `u` in `N` if `(u, v)` is an arc and `u` is the unique parent
of `v`. -/
def IsTreeChildOf (N : PhylogeneticNetwork X) (u v : N.V) : Prop :=
  N.digraph.Adj u v ∧ ∀ w : N.V, N.digraph.Adj w v → w = u

/-- Definitional unfolding of `PhylogeneticNetwork.IsTreeChildOf`. -/
lemma isTreeChildOf_def (N : PhylogeneticNetwork X) (u v : N.V) :
    N.IsTreeChildOf u v = (N.digraph.Adj u v ∧ ∀ w : N.V, N.digraph.Adj w v → w = u) := rfl

/-- Characterization of `PhylogeneticNetwork.IsTreeChildOf`. -/
@[grind =] theorem isTreeChildOf_iff {N : PhylogeneticNetwork X} {u v : N.V} :
    N.IsTreeChildOf u v ↔ N.digraph.Adj u v ∧ ∀ w : N.V, N.digraph.Adj w v → w = u := .rfl

/-- A phylogenetic network is tree-child if every non-leaf vertex has at least one tree-child. -/
def IsTreeChild (N : PhylogeneticNetwork X) : Prop :=
  ∀ u : N.V, u ∉ Set.range N.leaf → ∃ v : N.V, N.IsTreeChildOf u v

/-- Definitional unfolding of `PhylogeneticNetwork.IsTreeChild`. -/
lemma isTreeChild_def (N : PhylogeneticNetwork X) :
    N.IsTreeChild = ∀ u : N.V, u ∉ Set.range N.leaf → ∃ v : N.V, N.IsTreeChildOf u v := rfl

/-- Characterization of `PhylogeneticNetwork.IsTreeChild`. -/
@[grind =] theorem isTreeChild_iff {N : PhylogeneticNetwork X} :
    N.IsTreeChild ↔ ∀ u : N.V, u ∉ Set.range N.leaf → ∃ v : N.V, N.IsTreeChildOf u v := .rfl

/-- A phylogenetic network is normal if it is both tree-child and shortcut-free. -/
def IsNormal (N : PhylogeneticNetwork X) : Prop := N.IsTreeChild ∧ N.IsShortcutFree

/-- Definitional unfolding of `PhylogeneticNetwork.IsNormal`. -/
lemma isNormal_def (N : PhylogeneticNetwork X) :
    N.IsNormal = (N.IsTreeChild ∧ N.IsShortcutFree) := rfl

/-- Characterization of `PhylogeneticNetwork.IsNormal`. -/
@[grind =] theorem isNormal_iff {N : PhylogeneticNetwork X} :
    N.IsNormal ↔ N.IsTreeChild ∧ N.IsShortcutFree := .rfl

/-- Every normal network is tree-child. -/
theorem IsNormal.isTreeChild {N : PhylogeneticNetwork X} (h : N.IsNormal) : N.IsTreeChild := h.1

/-- Every normal network is shortcut-free. -/
theorem IsNormal.isShortcutFree {N : PhylogeneticNetwork X} (h : N.IsNormal) : N.IsShortcutFree :=
  h.2

/-- Leaf `x` is a visibility witness for vertex `v` if every directed path from `N.root` to
`N.leaf x` passes through `v`. -/
def IsVisibleWitness (N : PhylogeneticNetwork X) (v : N.V) (x : X) : Prop :=
  ∀ p : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x), p.IsPath → v ∈ p.vertices

/-- Definitional unfolding of `PhylogeneticNetwork.IsVisibleWitness`. -/
lemma isVisibleWitness_def (N : PhylogeneticNetwork X) (v : N.V) (x : X) :
    N.IsVisibleWitness v x =
      ∀ p : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x), p.IsPath → v ∈ p.vertices :=
  rfl

/-- Characterization of `PhylogeneticNetwork.IsVisibleWitness`. -/
@[grind =] theorem isVisibleWitness_iff {N : PhylogeneticNetwork X} {v : N.V} {x : X} :
    N.IsVisibleWitness v x ↔
      ∀ p : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x), p.IsPath → v ∈ p.vertices :=
  .rfl

/-- In a DAG, a visibility witness `x` for `v` guarantees `v` lies on every walk from `N.root` to
`N.leaf x`. -/
theorem IsVisibleWitness.mem_vertices {N : PhylogeneticNetwork X} {v : N.V} {x : X}
    (h : N.IsVisibleWitness v x) (p : TauCeti.ArrowWalk N.digraph.AdjHom N.root (N.leaf x)) :
    v ∈ p.vertices :=
  h p (N.isAcyclic.isPath_arrowWalk p)

/-- If `x` is a visibility witness for `v`, then `N.leaf x` is reachable from `v`. -/
theorem IsVisibleWitness.reachLe_leaf {N : PhylogeneticNetwork X} {v : N.V} {x : X}
    (h : N.IsVisibleWitness v x) : N.ReachLe (N.leaf x) v := by
  obtain ⟨p⟩ := reachLe_iff_nonempty_arrowWalk.mp (N.reachLe_root (N.leaf x))
  have hv : v ∈ p.vertices := h.mem_vertices p
  obtain ⟨_, p₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices N.V ⟨N.digraph.AdjHom⟩ N.root (N.leaf x) p v hv
  exact reachLe_iff_nonempty_arrowWalk.mpr ⟨p₂⟩

/-- A vertex `v` is visible in `N` if it admits a visibility witness `x : X`. -/
def IsVisible (N : PhylogeneticNetwork X) (v : N.V) : Prop := ∃ x : X, N.IsVisibleWitness v x

/-- Definitional unfolding of `PhylogeneticNetwork.IsVisible`. -/
lemma isVisible_def (N : PhylogeneticNetwork X) (v : N.V) :
    N.IsVisible v = ∃ x : X, N.IsVisibleWitness v x := rfl

/-- Characterization of `PhylogeneticNetwork.IsVisible`. -/
@[grind =] theorem isVisible_iff {N : PhylogeneticNetwork X} {v : N.V} :
    N.IsVisible v ↔ ∃ x : X, N.IsVisibleWitness v x := .rfl

end NetworkPredicates

section Clusters

variable {X : Type u} [Fintype X]

/-- The cluster `N.cluster v` of a vertex `v` in `N`, consisting of all leaves `x : X` reachable
from `v` by a directed path (`N.ReachLe (N.leaf x) v`). -/
noncomputable def cluster (N : PhylogeneticNetwork X) (v : N.V) : Finset X := by
  classical exact Finset.univ.filter (fun x : X ↦ N.ReachLe (N.leaf x) v)

/-- Definitional unfolding of `PhylogeneticNetwork.cluster`. -/
lemma cluster_def (N : PhylogeneticNetwork X) (v : N.V) :
    N.cluster v = @Finset.filter X (fun x : X ↦ N.ReachLe (N.leaf x) v)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `PhylogeneticNetwork.cluster`. -/
@[simp, grind =] theorem mem_cluster {N : PhylogeneticNetwork X} {v : N.V} {x : X} :
    x ∈ N.cluster v ↔ N.ReachLe (N.leaf x) v := by
  classical simp [cluster]

/-- The cluster of the root `N.root` is the entire ground set `Finset.univ`. -/
@[simp] theorem cluster_root (N : PhylogeneticNetwork X) : N.cluster N.root = Finset.univ := by
  ext x
  simp [N.reachLe_root]

/-- The cluster of a leaf `N.leaf x` is the singleton `{x}`. -/
@[simp] theorem cluster_leaf (N : PhylogeneticNetwork X) (x : X) :
    N.cluster (N.leaf x) = {x} := by
  ext y
  simp only [mem_cluster, reachLe_leaf_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ N.leaf.injective h, fun h ↦ h ▸ rfl⟩

/-- Every vertex cluster in `N` is nonempty. -/
theorem cluster_nonempty (N : PhylogeneticNetwork X) (v : N.V) : (N.cluster v).Nonempty :=
  let ⟨x, hx⟩ := N.exists_leaf_reachLe v
  ⟨x, mem_cluster.mpr hx⟩

/-- `N.cluster` is monotone with respect to `N.ReachLe`. -/
theorem cluster_mono {N : PhylogeneticNetwork X} {u v : N.V} (h : N.ReachLe u v) :
    N.cluster u ⊆ N.cluster v :=
  fun _ hx ↦ mem_cluster.mpr ((mem_cluster.mp hx).trans h)

/-- Comparable vertices have comparable clusters under inclusion. -/
theorem AreComparable.cluster_subset_or_subset {N : PhylogeneticNetwork X} {u v : N.V}
    (h : N.AreComparable u v) : N.cluster u ⊆ N.cluster v ∨ N.cluster v ⊆ N.cluster u :=
  h.elim (fun huv ↦ .inl (cluster_mono huv)) fun hvu ↦ .inr (cluster_mono hvu)

/-- Any visibility witness `x` for `v` belongs to `N.cluster v`. -/
theorem IsVisibleWitness.mem_cluster {N : PhylogeneticNetwork X} {v : N.V} {x : X}
    (h : N.IsVisibleWitness v x) : x ∈ N.cluster v :=
  PhylogeneticNetwork.mem_cluster.mpr h.reachLe_leaf

/-- The clustering system `N.clusteringSystem` of a phylogenetic network `N`, consisting of all
vertex clusters `N.cluster v` for `v : N.V`. -/
noncomputable def clusteringSystem (N : PhylogeneticNetwork X) : Finset (Finset X) :=
  @Finset.image N.V (Finset X) (Classical.decEq _) N.cluster Finset.univ

/-- Definitional unfolding of `PhylogeneticNetwork.clusteringSystem`. -/
lemma clusteringSystem_def (N : PhylogeneticNetwork X) :
    N.clusteringSystem = @Finset.image N.V (Finset X) (Classical.decEq _) N.cluster Finset.univ :=
  rfl

/-- Membership characterization for `PhylogeneticNetwork.clusteringSystem`. -/
@[simp, grind =] theorem mem_clusteringSystem {N : PhylogeneticNetwork X} {C : Finset X} :
    C ∈ N.clusteringSystem ↔ ∃ v : N.V, N.cluster v = C := by
  rw [clusteringSystem_def, @Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

/-- Every vertex cluster belongs to `N.clusteringSystem`. -/
theorem cluster_mem_clusteringSystem (N : PhylogeneticNetwork X) (v : N.V) :
    N.cluster v ∈ N.clusteringSystem :=
  mem_clusteringSystem.mpr ⟨v, rfl⟩

/-- The full ground set `Finset.univ` belongs to `N.clusteringSystem`. -/
theorem univ_mem_clusteringSystem (N : PhylogeneticNetwork X) :
    (Finset.univ : Finset X) ∈ N.clusteringSystem :=
  mem_clusteringSystem.mpr ⟨N.root, N.cluster_root⟩

/-- The empty set never belongs to `N.clusteringSystem`. -/
theorem empty_notMem_clusteringSystem (N : PhylogeneticNetwork X) :
    (∅ : Finset X) ∉ N.clusteringSystem := by
  rw [mem_clusteringSystem]
  rintro ⟨v, hv⟩
  obtain ⟨x, hx⟩ := N.cluster_nonempty v
  rw [hv] at hx
  exact Finset.notMem_empty x hx

/-- Every singleton `{x}` belongs to `N.clusteringSystem`. -/
theorem singleton_mem_clusteringSystem (N : PhylogeneticNetwork X) (x : X) :
    ({x} : Finset X) ∈ N.clusteringSystem :=
  mem_clusteringSystem.mpr ⟨N.leaf x, N.cluster_leaf x⟩

/-- A phylogenetic network `N` realizes a cluster family `ℭ` if `N.clusteringSystem = ℭ`. -/
def Realizes (N : PhylogeneticNetwork X) (ℭ : Finset (Finset X)) : Prop :=
  N.clusteringSystem = ℭ

/-- Definitional unfolding of `PhylogeneticNetwork.Realizes`. -/
lemma realizes_def (N : PhylogeneticNetwork X) (ℭ : Finset (Finset X)) :
    N.Realizes ℭ = (N.clusteringSystem = ℭ) := rfl

/-- Characterization of `PhylogeneticNetwork.Realizes`. -/
@[grind =] theorem realizes_iff {N : PhylogeneticNetwork X} {ℭ : Finset (Finset X)} :
    N.Realizes ℭ ↔ N.clusteringSystem = ℭ := .rfl

end Clusters

section IsoAndClasses

variable {X : Type u} [Fintype X]

/-- A leaf-preserving isomorphism between two phylogenetic networks `N` and `N'` on `X`: a
digraph isomorphism `N.digraph.Iso N'.digraph` that intertwines the leaf embeddings `N.leaf` and
`N'.leaf`. -/
structure Iso (N N' : PhylogeneticNetwork X) extends N.digraph.Iso N'.digraph where
  /-- Network isomorphisms preserve leaf labels. -/
  map_leaf : ∀ x : X, toFun (N.leaf x) = N'.leaf x

/-- `EquivLike` instance for phylogenetic network isomorphisms. -/
instance instEquivLikeIso {N N' : PhylogeneticNetwork X} : EquivLike (N.Iso N') N.V N'.V where
  coe ψ := ψ.toRelIso
  inv ψ := ψ.toRelIso.symm
  left_inv ψ := ψ.toRelIso.left_inv
  right_inv ψ := ψ.toRelIso.right_inv
  coe_injective' ψ₁ ψ₂ h _ := by
    cases ψ₁
    cases ψ₂
    congr 1
    exact DFunLike.coe_injective h

/-- Extensionality for phylogenetic network isomorphisms. -/
@[ext] theorem Iso.ext {N N' : PhylogeneticNetwork X} {ψ₁ ψ₂ : N.Iso N'}
    (h : ∀ v : N.V, ψ₁ v = ψ₂ v) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ h

/-- The identity isomorphism of a phylogenetic network `N`. -/
def Iso.refl (N : PhylogeneticNetwork X) : N.Iso N where
  toRelIso := RelIso.refl N.digraph.Adj
  map_leaf _ := rfl

/-- The inverse of a phylogenetic network isomorphism. -/
def Iso.symm {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') : N'.Iso N where
  toRelIso := ψ.toRelIso.symm
  map_leaf x := by
    change ψ.toRelIso.symm (N'.leaf x) = N.leaf x
    have hx : ψ.toRelIso (N.leaf x) = N'.leaf x := ψ.map_leaf x
    rw [← hx]
    exact ψ.toRelIso.symm_apply_apply (N.leaf x)

/-- Composition of phylogenetic network isomorphisms. -/
def Iso.trans {N₁ N₂ N₃ : PhylogeneticNetwork X} (ψ₁ : N₁.Iso N₂) (ψ₂ : N₂.Iso N₃) :
    N₁.Iso N₃ where
  toRelIso := ψ₁.toRelIso.trans ψ₂.toRelIso
  map_leaf x := by
    change ψ₂.toRelIso (ψ₁.toRelIso (N₁.leaf x)) = N₃.leaf x
    have h₁ : ψ₁.toRelIso (N₁.leaf x) = N₂.leaf x := ψ₁.map_leaf x
    have h₂ : ψ₂.toRelIso (N₂.leaf x) = N₃.leaf x := ψ₂.map_leaf x
    rw [h₁, h₂]

/-- Forward evaluation of `Iso.refl`. -/
@[simp] theorem Iso.refl_apply (N : PhylogeneticNetwork X) (v : N.V) : Iso.refl N v = v := rfl

/-- Forward evaluation of `Iso.trans`. -/
@[simp] theorem Iso.trans_apply {N₁ N₂ N₃ : PhylogeneticNetwork X} (ψ₁ : N₁.Iso N₂)
    (ψ₂ : N₂.Iso N₃) (v : N₁.V) : Iso.trans ψ₁ ψ₂ v = ψ₂ (ψ₁ v) := rfl

/-- Cancellation `ψ (ψ.symm w) = w`. -/
@[simp] theorem Iso.apply_symm_apply {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (w : N'.V) :
    ψ (Iso.symm ψ w) = w :=
  ψ.toRelIso.apply_symm_apply w

/-- Cancellation `ψ.symm (ψ v) = v`. -/
@[simp] theorem Iso.symm_apply_apply {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (v : N.V) :
    Iso.symm ψ (ψ v) = v :=
  ψ.toRelIso.symm_apply_apply v

/-- Leaf preservation under `ψ`. -/
@[simp] theorem Iso.apply_leaf {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (x : X) :
    ψ (N.leaf x) = N'.leaf x :=
  ψ.map_leaf x

/-- Leaf preservation under `ψ.symm`. -/
theorem Iso.symm_apply_leaf {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') (x : X) :
    Iso.symm ψ (N'.leaf x) = N.leaf x :=
  (Iso.symm ψ).map_leaf x

/-- A network isomorphism is injective on vertices. -/
theorem Iso.injective {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') : Function.Injective ψ :=
  EquivLike.injective ψ

/-- A network isomorphism is surjective on vertices. -/
theorem Iso.surjective {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') : Function.Surjective ψ :=
  EquivLike.surjective ψ

/-- A network isomorphism preserves and reflects directed arcs. -/
theorem Iso.map_rel_iff {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') {u v : N.V} :
    N'.digraph.Adj (ψ u) (ψ v) ↔ N.digraph.Adj u v :=
  ψ.toRelIso.map_rel_iff

/-- A network isomorphism maps `N.root` to `N'.root`. -/
@[simp] theorem Iso.map_root {N N' : PhylogeneticNetwork X} (ψ : N.Iso N') :
    ψ N.root = N'.root :=
  N'.eq_root_of_isSource ((Digraph.Iso.isSource_iff ψ.toRelIso).mpr N.isSource_root)

/-- Two phylogenetic networks on `X` are isomorphic if there exists a leaf-preserving network
isomorphism between them. -/
def IsIsomorphic (N N' : PhylogeneticNetwork X) : Prop := Nonempty (N.Iso N')

/-- Definitional unfolding of `PhylogeneticNetwork.IsIsomorphic`. -/
lemma isIsomorphic_def (N N' : PhylogeneticNetwork X) :
    N.IsIsomorphic N' = Nonempty (N.Iso N') := rfl

/-- Characterization of `PhylogeneticNetwork.IsIsomorphic`. -/
@[grind =] theorem isIsomorphic_iff {N N' : PhylogeneticNetwork X} :
    N.IsIsomorphic N' ↔ Nonempty (N.Iso N') := .rfl

/-- Reflexivity of network isomorphism. -/
@[refl] theorem IsIsomorphic.refl (N : PhylogeneticNetwork X) : N.IsIsomorphic N := ⟨Iso.refl N⟩

/-- Symmetry of network isomorphism. -/
@[symm] theorem IsIsomorphic.symm {N N' : PhylogeneticNetwork X} (h : N.IsIsomorphic N') :
    N'.IsIsomorphic N :=
  ⟨Iso.symm h.some⟩

/-- Transitivity of network isomorphism. -/
@[trans] theorem IsIsomorphic.trans {N₁ N₂ N₃ : PhylogeneticNetwork X} (h₁ : N₁.IsIsomorphic N₂)
    (h₂ : N₂.IsIsomorphic N₃) : N₁.IsIsomorphic N₃ :=
  ⟨Iso.trans h₁.some h₂.some⟩

end IsoAndClasses

/-- The setoid of leaf-preserving network isomorphisms on `PhylogeneticNetwork X`. -/
def isoSetoid (X : Type u) [Fintype X] : Setoid (PhylogeneticNetwork X) where
  r := IsIsomorphic
  iseqv := ⟨IsIsomorphic.refl, IsIsomorphic.symm, IsIsomorphic.trans⟩

section NetworkClasses

variable {X : Type u} [Fintype X]

/-- A phylogenetic network `N` satisfies the path-comparability condition (PCC) if two vertices
are comparable under `N.ReachLe` if and only if their clusters are comparable under inclusion. -/
def SatisfiesPCC (N : PhylogeneticNetwork X) : Prop :=
  ∀ u v : N.V, N.AreComparable u v ↔ N.cluster u ⊆ N.cluster v ∨ N.cluster v ⊆ N.cluster u

/-- Definitional unfolding of `PhylogeneticNetwork.SatisfiesPCC`. -/
lemma satisfiesPCC_def (N : PhylogeneticNetwork X) :
    N.SatisfiesPCC =
      ∀ u v : N.V, N.AreComparable u v ↔ N.cluster u ⊆ N.cluster v ∨ N.cluster v ⊆ N.cluster u :=
  rfl

/-- Characterization of `PhylogeneticNetwork.SatisfiesPCC`. -/
@[grind =] theorem satisfiesPCC_iff {N : PhylogeneticNetwork X} :
    N.SatisfiesPCC ↔
      ∀ u v : N.V, N.AreComparable u v ↔ N.cluster u ⊆ N.cluster v ∨ N.cluster v ⊆ N.cluster u :=
  .rfl

/-- A phylogenetic network is semi-regular if it is shortcut-free and satisfies the
path-comparability condition (PCC). -/
def IsSemiRegular (N : PhylogeneticNetwork X) : Prop := N.IsShortcutFree ∧ N.SatisfiesPCC

/-- Definitional unfolding of `PhylogeneticNetwork.IsSemiRegular`. -/
lemma isSemiRegular_def (N : PhylogeneticNetwork X) :
    N.IsSemiRegular = (N.IsShortcutFree ∧ N.SatisfiesPCC) := rfl

/-- Characterization of `PhylogeneticNetwork.IsSemiRegular`. -/
@[grind =] theorem isSemiRegular_iff {N : PhylogeneticNetwork X} :
    N.IsSemiRegular ↔ N.IsShortcutFree ∧ N.SatisfiesPCC := .rfl

/-- Every semi-regular network is shortcut-free. -/
theorem IsSemiRegular.isShortcutFree {N : PhylogeneticNetwork X} (h : N.IsSemiRegular) :
    N.IsShortcutFree := h.1

/-- Every semi-regular network satisfies the path-comparability condition (PCC). -/
theorem IsSemiRegular.satisfiesPCC {N : PhylogeneticNetwork X} (h : N.IsSemiRegular) :
    N.SatisfiesPCC := h.2

/-- A phylogenetic network `N` is phylogenetic if no vertex has outdegree `1` and indegree at most
`1`. -/
def IsPhylogenetic (N : PhylogeneticNetwork X) : Prop :=
  ∀ v : N.V, ¬ (N.digraph.outDegree v = 1 ∧ N.digraph.inDegree v ≤ 1)

/-- Definitional unfolding of `PhylogeneticNetwork.IsPhylogenetic`. -/
lemma isPhylogenetic_def (N : PhylogeneticNetwork X) :
    N.IsPhylogenetic = ∀ v : N.V, ¬ (N.digraph.outDegree v = 1 ∧ N.digraph.inDegree v ≤ 1) :=
  rfl

/-- Characterization of `PhylogeneticNetwork.IsPhylogenetic`. -/
@[grind =] theorem isPhylogenetic_iff {N : PhylogeneticNetwork X} :
    N.IsPhylogenetic ↔ ∀ v : N.V, ¬ (N.digraph.outDegree v = 1 ∧ N.digraph.inDegree v ≤ 1) :=
  .rfl

/-- A phylogenetic network `N` is strong-phylogenetic if no vertex has outdegree `1`. -/
def IsStrongPhylogenetic (N : PhylogeneticNetwork X) : Prop :=
  ∀ v : N.V, N.digraph.outDegree v ≠ 1

/-- Definitional unfolding of `PhylogeneticNetwork.IsStrongPhylogenetic`. -/
lemma isStrongPhylogenetic_def (N : PhylogeneticNetwork X) :
    N.IsStrongPhylogenetic = ∀ v : N.V, N.digraph.outDegree v ≠ 1 := rfl

/-- Characterization of `PhylogeneticNetwork.IsStrongPhylogenetic`. -/
@[grind =] theorem isStrongPhylogenetic_iff {N : PhylogeneticNetwork X} :
    N.IsStrongPhylogenetic ↔ ∀ v : N.V, N.digraph.outDegree v ≠ 1 := .rfl

/-- Every strong-phylogenetic network is phylogenetic. -/
theorem IsStrongPhylogenetic.isPhylogenetic {N : PhylogeneticNetwork X}
    (h : N.IsStrongPhylogenetic) : N.IsPhylogenetic :=
  fun v hv ↦ h v hv.1

/-- A phylogenetic network `N` is separated if every vertex with indegree greater than `1` has
outdegree `1`. -/
def IsSeparated (N : PhylogeneticNetwork X) : Prop :=
  ∀ v : N.V, 1 < N.digraph.inDegree v → N.digraph.outDegree v = 1

/-- Definitional unfolding of `PhylogeneticNetwork.IsSeparated`. -/
lemma isSeparated_def (N : PhylogeneticNetwork X) :
    N.IsSeparated = ∀ v : N.V, 1 < N.digraph.inDegree v → N.digraph.outDegree v = 1 := rfl

/-- Characterization of `PhylogeneticNetwork.IsSeparated`. -/
@[grind =] theorem isSeparated_iff {N : PhylogeneticNetwork X} :
    N.IsSeparated ↔ ∀ v : N.V, 1 < N.digraph.inDegree v → N.digraph.outDegree v = 1 := .rfl

/-- A vertex `v` is a reticulation vertex of `N` if it has at least two parents
(`1 < inDegree v`). -/
def IsReticulation (N : PhylogeneticNetwork X) (v : N.V) : Prop :=
  1 < N.digraph.inDegree v

/-- Definitional unfolding of `PhylogeneticNetwork.IsReticulation`. -/
lemma isReticulation_def (N : PhylogeneticNetwork X) (v : N.V) :
    N.IsReticulation v = (1 < N.digraph.inDegree v) := rfl

/-- Characterization of `PhylogeneticNetwork.IsReticulation`. -/
@[grind =] theorem isReticulation_iff {N : PhylogeneticNetwork X} {v : N.V} :
    N.IsReticulation v ↔ 1 < N.digraph.inDegree v := .rfl

/-- The number of reticulation vertices in `N`. -/
noncomputable def reticulationCount (N : PhylogeneticNetwork X) : ℕ :=
  (@Finset.filter N.V N.IsReticulation (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `PhylogeneticNetwork.reticulationCount`. -/
lemma reticulationCount_def (N : PhylogeneticNetwork X) :
    N.reticulationCount =
      (@Finset.filter N.V N.IsReticulation (Classical.decPred _) Finset.univ).card :=
  rfl

/-- `N.reticulationCount` equals `Set.ncard {v : N.V | N.IsReticulation v}`. -/
theorem reticulationCount_eq_ncard (N : PhylogeneticNetwork X) :
    N.reticulationCount = {v : N.V | N.IsReticulation v}.ncard := by
  classical
  rw [reticulationCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Finset.mem_coe, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq]

end NetworkClasses

end PhylogeneticNetwork

end Papers.arxiv_2609_13336
