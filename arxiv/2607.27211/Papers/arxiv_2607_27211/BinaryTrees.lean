module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. O. Ivanov, A. A. Tuzhilin, "Minimal Fillings of Finite Metric Spaces and Convex Polyhedra",
arXiv:2607.27211, https://arxiv.org/abs/2607.27211. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Basic.Finite.Sum

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Binary Trees, 2-Cuts, and Moustache Pruning

Formalization under standard Lean axioms of the binary-tree, 2-cut, fundamental edge-cut,
and moustache-pruning foundations from A. O. Ivanov and A. A. Tuzhilin, *Minimal Fillings of
Finite Metric Spaces and Convex Polyhedra* (`arXiv:2607.27211`, Sections 1, 2.1, 2.2, and 3):

1. **Binary trees (`SimpleGraph.IsBinaryTree`)**: finite trees with boundary `ι : M ↪ V` where
   every vertex has degree `1` or `3`, and degree-`1` vertices are precisely `Set.range ι`.
2. **Counting and existence**: `2 ≤ Fintype.card M`, `Fintype.card V = 2 * Fintype.card M - 2`,
   `Fintype.card G.edgeSet = 2 * Fintype.card M - 3`, `1 ≤ Fintype.card G.edgeSet`,
   `Fintype.card G.edgeSet ≤ Fintype.card (⊤ : SimpleGraph M).edgeSet`, and existence on
   `M ⊕ Fin (Fintype.card M - 2)` whenever `2 ≤ Fintype.card M`.
3. **2-cuts (`SimpleGraph.TwoCut`)**: unordered partitions of `M` into two nonempty complementary
   subsets, vertex/edge crossing predicates, and `Fintype.card (TwoCut M) = 2 ^ (|M| - 1) - 1`.
4. **Edge cuts (`SimpleGraph.IsBinaryTree.edgeCut`)**: the injective map from tree edges to
   2-cuts of `M`, path-traversal equivalence, and unique boundary edges.
5. **Moustaches and pruning (`SimpleGraph.IsMoustache`, `IsBinaryTree.prune_moustache`)**:
   existence of moustaches for `|M| ≥ 3` and two disjoint moustaches for `|M| ≥ 4`, and
   pruning a moustache with exact `uniquePath` and `edgeCut` correspondence.

## Main declarations

- `IsBinaryTree`, `isBinaryTree_def`, `isBinaryTree_iff`,
  `IsBinaryTree.isTree`, `IsBinaryTree.ncard_neighborSet_eq_one_or_three`,
  `IsBinaryTree.ncard_neighborSet_eq_one_iff`,
  `IsBinaryTree.degree_eq_one_or_three`, `IsBinaryTree.degree_eq_one_iff`,
  `IsBinaryTree.degree_eq_one_of_mem`,
  `IsBinaryTree.degree_eq_three_of_notMem`
- `IsBinaryTree.two_le_card`, `IsBinaryTree.card_verts`,
  `IsBinaryTree.card_verts_add_two`, `IsBinaryTree.card_edgeSet`,
  `IsBinaryTree.card_edgeSet_add_three`,
  `IsBinaryTree.one_le_card_edgeSet`,
  `IsBinaryTree.card_edgeSet_le_card_edgeSet_top`,
  `IsBinaryTree.exists_of_two_le_card`
- `TwoCut`, `TwoCut.mk`, `TwoCut.mk'`,
  `TwoCut.mk'_compl`, `TwoCut.ext_iff`, `TwoCut.Crosses`,
  `TwoCut.CrossesEdge`, `card_twoCut`, `one_le_card_twoCut`
- `IsBinaryTree.edgeCut`,
  `IsBinaryTree.crosses_edgeCut_iff_mem_edges_uniquePath`,
  `IsBinaryTree.crossesEdge_edgeCut_iff`,
  `IsBinaryTree.edgeCut_injective`,
  `IsBinaryTree.existsUnique_edge_of_mem`
- `IsMoustache`, `IsBinaryTree.exists_moustache`,
  `IsBinaryTree.exists_two_disjoint_moustaches`,
  `IsBinaryTree.disjoint_pairs_of_isMoustache_ne`,
  `IsBinaryTree.pruneEmb`, `IsMoustache.pruneEdgeMap`,
  `card_prune_boundary`, `IsBinaryTree.prune_moustache`

## Source correspondence

Corresponds to `T-poly-art-eng.tex`:
- Section 1 (line 118) & Section 2.1 (lines 138–140): `IsBinaryTree`,
  `TwoCut`, `IsBinaryTree.edgeCut`, `IsMoustache`.
- Section 2.2 (`prop:mult_tour_edges_pairs`, line 200):
  `IsBinaryTree.existsUnique_edge_of_mem`.
- Section 3 (lines 250, 265–267): `card_twoCut`,
  `IsBinaryTree.exists_moustache`,
  `IsBinaryTree.exists_two_disjoint_moustaches`,
  `IsBinaryTree.prune_moustache`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_27211

open SimpleGraph

/-! ### Binary Trees -/

section BinaryTree

/-- A finite simple graph `G` with boundary embedding `ι : M ↪ V` is a *binary tree* if `G` is a
tree, every vertex has degree `1` or `3`, and the vertices of degree `1` are exactly `Set.range ι`.
-/
def IsBinaryTree {M V : Type*} (G : SimpleGraph V) (ι : M ↪ V) : Prop :=
  G.IsTree ∧ (∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3) ∧
    (∀ v : V, (G.neighborSet v).ncard = 1 ↔ v ∈ Set.range ι)

/-- Definitional unfolding of `SimpleGraph.IsBinaryTree`. -/
theorem isBinaryTree_def {M V : Type*} (G : SimpleGraph V) (ι : M ↪ V) :
    IsBinaryTree G ι = (G.IsTree ∧
      (∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3) ∧
      (∀ v : V, (G.neighborSet v).ncard = 1 ↔ v ∈ Set.range ι)) := rfl

@[simp, grind =]
theorem isBinaryTree_iff {M V : Type*} {G : SimpleGraph V} {ι : M ↪ V} :
    IsBinaryTree G ι ↔ G.IsTree ∧
      (∀ v : V, (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3) ∧
      (∀ v : V, (G.neighborSet v).ncard = 1 ↔ v ∈ Set.range ι) := Iff.rfl

variable {M M' V V' : Type*}

/-- Every binary tree is a tree. -/
theorem IsBinaryTree.isTree {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) : G.IsTree :=
  hG.1

/-- Every vertex of a binary tree has neighbor-set cardinality `1` or `3`. -/
theorem IsBinaryTree.ncard_neighborSet_eq_one_or_three {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (v : V) :
    (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3 := hG.2.1 v

/-- A vertex of a binary tree has neighbor-set cardinality `1` iff it lies in the boundary range. -/
theorem IsBinaryTree.ncard_neighborSet_eq_one_iff {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (v : V) :
    (G.neighborSet v).ncard = 1 ↔ v ∈ Set.range ι := hG.2.2 v

theorem IsBinaryTree.ncard_neighborSet_eq_one_of_mem {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {v : V} (hv : v ∈ Set.range ι) : (G.neighborSet v).ncard = 1 :=
  (hG.ncard_neighborSet_eq_one_iff v).mpr hv

theorem IsBinaryTree.ncard_neighborSet_apply {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (m : M) : (G.neighborSet (ι m)).ncard = 1 :=
  hG.ncard_neighborSet_eq_one_of_mem ⟨m, rfl⟩

theorem IsBinaryTree.ncard_neighborSet_eq_three_of_notMem {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {v : V} (hv : v ∉ Set.range ι) : (G.neighborSet v).ncard = 3 :=
  (hG.ncard_neighborSet_eq_one_or_three v).resolve_left
    ((hG.ncard_neighborSet_eq_one_iff v).not.mpr hv)

section DecidableDegree
variable {G : SimpleGraph V} {ι : M ↪ V}

/-- Every vertex of a binary tree has degree `1` or `3`. -/
theorem IsBinaryTree.degree_eq_one_or_three [G.LocallyFinite] (hG : IsBinaryTree G ι) (v : V) :
    G.degree v = 1 ∨ G.degree v = 3 := by
  simpa [ncard_neighborSet] using hG.ncard_neighborSet_eq_one_or_three v

/-- A vertex of a binary tree has degree `1` iff it lies in the boundary range. -/
theorem IsBinaryTree.degree_eq_one_iff [G.LocallyFinite] (hG : IsBinaryTree G ι) (v : V) :
    G.degree v = 1 ↔ v ∈ Set.range ι := by
  simpa [ncard_neighborSet] using hG.ncard_neighborSet_eq_one_iff v

/-- Any vertex in the boundary range of a binary tree has degree `1`. -/
theorem IsBinaryTree.degree_eq_one_of_mem [G.LocallyFinite] (hG : IsBinaryTree G ι) {v : V}
    (hv : v ∈ Set.range ι) :
    G.degree v = 1 := (hG.degree_eq_one_iff v).mpr hv

theorem IsBinaryTree.degree_eq_one_apply [G.LocallyFinite] (hG : IsBinaryTree G ι) (m : M) :
    G.degree (ι m) = 1 :=
  hG.degree_eq_one_of_mem ⟨m, rfl⟩

/-- Any internal vertex (outside the boundary range) of a binary tree has degree `3`. -/
theorem IsBinaryTree.degree_eq_three_of_notMem [G.LocallyFinite] (hG : IsBinaryTree G ι) {v : V}
    (hv : v ∉ Set.range ι) : G.degree v = 3 := by
  simpa [ncard_neighborSet] using hG.ncard_neighborSet_eq_three_of_notMem hv

end DecidableDegree

/-- Transport of `IsBinaryTree` along a graph isomorphism and a boundary equivalence. -/
theorem Iso.isBinaryTree_iff {G : SimpleGraph V} {H : SimpleGraph V'} [G.LocallyFinite]
    [H.LocallyFinite] (φ : G ≃g H) {ι : M ↪ V} {ι' : M' ↪ V'}
    (hι : Set.range ι' = φ '' Set.range ι) :
    IsBinaryTree H ι' ↔ IsBinaryTree G ι := by
  classical
  have hnc : ∀ v : V, (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := fun v ↦ by
    rw [ncard_neighborSet, ncard_neighborSet, φ.degree_eq]
  rw [isBinaryTree_def H ι', isBinaryTree_def G ι, φ.isTree_iff]
  refine ⟨fun ⟨ht, h13, h1⟩ ↦ ⟨ht, fun v ↦ by simpa [hnc v] using h13 (φ v), fun v ↦ ?_⟩,
    fun ⟨ht, h13, h1⟩ ↦ ⟨ht, fun v' ↦ ?_, fun v' ↦ ?_⟩⟩
  · rw [← hnc v, h1 (φ v), hι, φ.injective.mem_set_image]
  · obtain ⟨v, rfl⟩ := φ.surjective v'; simpa [hnc v] using h13 v
  · obtain ⟨v, rfl⟩ := φ.surjective v'; rw [hnc v, h1 v, hι, φ.injective.mem_set_image]

end BinaryTree

/-! ### Counting Lemmas and Existence of Binary Trees -/

section Counting
variable {M V : Type*} {G : SimpleGraph V} {ι : M ↪ V}

/-- Every finite binary tree has at least two vertices. -/
theorem IsBinaryTree.nontrivial_verts [Finite V] (hG : IsBinaryTree G ι) : Nontrivial V := by
  classical
  let _ := Fintype.ofFinite V
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  obtain ⟨v⟩ := hG.isTree.connected.nonempty
  have hdeg : G.degree v = 0 := G.degree_eq_zero_of_subsingleton v
  rcases hG.degree_eq_one_or_three v with h | h <;> omega

/-- Every finite binary tree has at least two boundary vertices: `2 ≤ Fintype.card M`. -/
theorem IsBinaryTree.two_le_card [Fintype M] [Finite V] (hG : IsBinaryTree G ι) :
    2 ≤ Fintype.card M := by
  classical
  let _ := Fintype.ofFinite V
  have := hG.nontrivial_verts
  obtain ⟨u, v, huv, hu, hv⟩ := hG.isTree.exists_ne_and_degree_eq_one
  obtain ⟨m₁, hm₁⟩ := (hG.degree_eq_one_iff u).mp hu
  obtain ⟨m₂, hm₂⟩ := (hG.degree_eq_one_iff v).mp hv
  exact Fintype.one_lt_card_iff.mpr
    ⟨m₁, m₂, fun h ↦ huv (hm₁.symm.trans ((congrArg ι h).trans hm₂))⟩

/-- Vertex-counting identity for a binary tree: `Fintype.card V + 2 = 2 * Fintype.card M`. -/
theorem IsBinaryTree.card_verts_add_two [Fintype M] [Fintype V] (hG : IsBinaryTree G ι) :
    Fintype.card V + 2 = 2 * Fintype.card M := by
  classical
  let B : Finset V := Finset.univ.map ι
  have hB_card : B.card = Fintype.card M := by simp [B]
  have hB_mem : ∀ v : V, v ∈ B ↔ v ∈ Set.range ι := fun v ↦ by simp [B]
  have hsum_deg : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v = ∑ v ∈ B, G.degree v + ∑ v ∈ Bᶜ, G.degree v :=
    (Finset.sum_add_sum_compl B (fun v ↦ G.degree v)).symm
  have hsum_B : ∑ v ∈ B, G.degree v = B.card :=
    (Finset.sum_congr rfl fun v hv ↦ hG.degree_eq_one_of_mem ((hB_mem v).mp hv)).trans (by simp)
  have hsum_Bc : ∑ v ∈ Bᶜ, G.degree v = 3 * Bᶜ.card :=
    (Finset.sum_congr rfl fun v hv ↦
      hG.degree_eq_three_of_notMem ((hB_mem v).not.mp (Finset.mem_compl.mp hv))).trans
      (by simp [mul_comm])
  have hcard_compl : B.card + Bᶜ.card = Fintype.card V := Finset.card_add_card_compl B
  have htree_edges : G.edgeFinset.card + 1 = Fintype.card V := hG.isTree.card_edgeFinset
  omega

/-- Exact vertex count of a binary tree: `Fintype.card V = 2 * Fintype.card M - 2`. -/
theorem IsBinaryTree.card_verts [Fintype M] [Fintype V] (hG : IsBinaryTree G ι) :
    Fintype.card V = 2 * Fintype.card M - 2 := by have := hG.card_verts_add_two; omega

/-- Edge-counting identity for a binary tree: `Fintype.card G.edgeSet + 3 = 2 * Fintype.card M`. -/
theorem IsBinaryTree.card_edgeSet_add_three [Fintype M] [Finite V] [Fintype G.edgeSet]
    (hG : IsBinaryTree G ι) :
    Fintype.card G.edgeSet + 3 = 2 * Fintype.card M := by
  let _ := Fintype.ofFinite V
  have := hG.isTree.card_edgeFinset; have := G.card_edgeSet; have := hG.card_verts_add_two; omega

/-- Exact edge count of a binary tree: `Fintype.card G.edgeSet = 2 * Fintype.card M - 3`. -/
theorem IsBinaryTree.card_edgeSet [Fintype M] [Finite V] [Fintype G.edgeSet]
    (hG : IsBinaryTree G ι) :
    Fintype.card G.edgeSet = 2 * Fintype.card M - 3 := by
  have := hG.card_edgeSet_add_three; omega

/-- Every finite binary tree has at least one edge. -/
theorem IsBinaryTree.one_le_card_edgeSet [Finite V] [Fintype G.edgeSet]
    (hG : IsBinaryTree G ι) :
    1 ≤ Fintype.card G.edgeSet := by
  let _ := Fintype.ofFinite V
  have hfinM : Finite M := Finite.of_injective ι ι.injective
  let _ := Fintype.ofFinite M
  have := hG.two_le_card; have := hG.card_edgeSet_add_three; omega

/-- The edge count of a binary tree on boundary `M` is at most the edge count of the complete graph
on `M`. -/
theorem IsBinaryTree.card_edgeSet_le_card_edgeSet_top [Finite V] [Fintype G.edgeSet]
    [Fintype (⊤ : SimpleGraph M).edgeSet] (hG : IsBinaryTree G ι) :
    Fintype.card G.edgeSet ≤ Fintype.card (⊤ : SimpleGraph M).edgeSet := by
  classical
  have hfinM : Finite M := Finite.of_injective ι ι.injective
  let _ := Fintype.ofFinite M
  have hm : 2 ≤ Fintype.card M := hG.two_le_card
  have he : Fintype.card G.edgeSet + 3 = 2 * Fintype.card M := hG.card_edgeSet_add_three
  have htop : Fintype.card (⊤ : SimpleGraph M).edgeSet = (Fintype.card M).choose 2 := by
    rw [SimpleGraph.card_edgeSet]; convert card_edgeFinset_top_eq_card_choose_two (V := M)
  rw [htop, Nat.choose_two_right]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  rw [hk] at he ⊢
  have hpoly : (k + 2) * (k + 2 - 1) = k * k + 3 * k + 2 := by
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub]; simp only [Nat.add_mul, Nat.mul_add]; omega
  have hsq : k ≤ k * k := Nat.le_mul_self k
  exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by omega)

end Counting

section Existence

private def caterpillarAttach (k : ℕ) (m : Fin (k + 3)) : Fin (k + 1) :=
  ⟨min (m.1 - 1) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private def caterpillarGraph (k : ℕ) : SimpleGraph (Fin (k + 3) ⊕ Fin (k + 1)) where
  Adj u v := match u, v with
    | .inl m, .inr j => caterpillarAttach k m = j
    | .inr j, .inl m => caterpillarAttach k m = j
    | .inr i, .inr j => (pathGraph (k + 1)).Adj i j
    | .inl _, .inl _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp_all only; exact (pathGraph (k + 1)).adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    cases u with | inl => exact h | inr => exact (pathGraph (k + 1)).irrefl h⟩

private lemma connected_caterpillarGraph (k : ℕ) : (caterpillarGraph k).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inr 0, fun v ↦ ?_⟩
  let f : pathGraph (k + 1) →g caterpillarGraph k := ⟨Sum.inr, fun h ↦ h⟩
  cases v with
  | inr j => exact ((connected_pathGraph_add_one k) 0 j).map f
  | inl m =>
    exact (((connected_pathGraph_add_one k) 0 (caterpillarAttach k m)).map f).trans
      (Adj.reachable rfl)

private lemma isAcyclic_caterpillarGraph (k : ℕ) : (caterpillarGraph k).IsAcyclic := by
  let height : Fin (k + 3) ⊕ Fin (k + 1) → ℕ := fun | .inr j => j.1 | .inl _ => k + 1
  refine isAcyclic_of_forall_adj_le_eq height fun v u w hvu hvw hu hw ↦ ?_
  cases v with
  | inl m =>
    cases u with
    | inl => exact False.elim hvu
    | inr iu => cases w with
      | inl => exact False.elim hvw
      | inr iw =>
        change caterpillarAttach k m = iu at hvu; change caterpillarAttach k m = iw at hvw
        exact congrArg Sum.inr (hvu.symm.trans hvw)
  | inr j =>
    cases u with
    | inl => exact absurd hu (by simp [height]; omega)
    | inr iu => cases w with
      | inl => exact absurd hw (by simp [height]; omega)
      | inr iw =>
        change (pathGraph (k + 1)).Adj j iu at hvu; change (pathGraph (k + 1)).Adj j iw at hvw
        rw [pathGraph_adj] at hvu hvw
        have hiu : iu.1 ≤ j.1 := hu; have hiw : iw.1 ≤ j.1 := hw
        exact congrArg Sum.inr (Fin.ext (by omega))

private lemma card_caterpillar_inr (k : ℕ) (j : Fin (k + 1)) :
    (Finset.univ.filter (fun m : Fin (k + 3) ↦ caterpillarAttach k m = j)).card +
      (Finset.univ.filter (fun i : Fin (k + 1) ↦ (pathGraph (k + 1)).Adj j i)).card = 3 := by
  by_cases hk : k = 0
  · subst hk
    have h1 : Finset.univ.filter (fun m : Fin 3 ↦ caterpillarAttach 0 m = j) = Finset.univ := by
      ext m; simp [caterpillarAttach, Fin.eq_zero j]
    have h2 : Finset.univ.filter (fun i : Fin 1 ↦ (pathGraph 1).Adj j i) = ∅ := by
      ext i; simp [Fin.eq_zero j, Fin.eq_zero i]
    simp [h1, h2]
  · by_cases hj0 : j.1 = 0
    · have h1 : Finset.univ.filter (fun m : Fin (k + 3) ↦ caterpillarAttach k m = j) =
          {(0 : Fin (k + 3)), (1 : Fin (k + 3))} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, caterpillarAttach, hj0]
        change min (m.1 - 1) k = 0 ↔ m.1 = 0 ∨ m.1 = 1; have hm := m.2; omega
      have h2 : Finset.univ.filter (fun i : Fin (k + 1) ↦ (pathGraph (k + 1)).Adj j i) =
          {⟨1, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          pathGraph_adj, hj0, Fin.ext_iff]; omega
      rw [h1, h2, Finset.card_pair (by simp), Finset.card_singleton]
    · by_cases hjk : j.1 = k
      · have h1 : Finset.univ.filter (fun m : Fin (k + 3) ↦ caterpillarAttach k m = j) =
            {⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, caterpillarAttach, hjk]; omega
        have h2 : Finset.univ.filter (fun i : Fin (k + 1) ↦ (pathGraph (k + 1)).Adj j i) =
            {⟨k - 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            pathGraph_adj, hjk, Fin.ext_iff]; have hi := i.2; omega
        rw [h1, h2, Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_singleton]
      · have h1 : Finset.univ.filter (fun m : Fin (k + 3) ↦ caterpillarAttach k m = j) =
            {⟨j.1 + 1, by omega⟩} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, caterpillarAttach]; have hj := j.2; omega
        have h2 : Finset.univ.filter (fun i : Fin (k + 1) ↦ (pathGraph (k + 1)).Adj j i) =
            {⟨j.1 - 1, by omega⟩, ⟨j.1 + 1, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, pathGraph_adj, Fin.ext_iff]; have hj := j.2; have hi := i.2; omega
        rw [h1, h2, Finset.card_singleton,
          Finset.card_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]

private lemma isBinaryTree_caterpillarGraph (k : ℕ) :
    IsBinaryTree (caterpillarGraph k) ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  have hinl : ∀ m : Fin (k + 3), ((caterpillarGraph k).neighborSet (.inl m)).ncard = 1 := fun m ↦ by
    have hset : (caterpillarGraph k).neighborSet (.inl m) = {.inr (caterpillarAttach k m)} := by
      ext w; cases w with | inl => simp [caterpillarGraph] | inr => simp [caterpillarGraph, eq_comm]
    simp [hset]
  have hinr : ∀ j : Fin (k + 1), ((caterpillarGraph k).neighborSet (.inr j)).ncard = 3 := fun j ↦ by
    let S₁ : Finset (Fin (k + 3)) := Finset.univ.filter fun m ↦ caterpillarAttach k m = j
    let S₂ : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ (pathGraph (k + 1)).Adj j i
    have heq : (caterpillarGraph k).neighborFinset (.inr j) =
        S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext w; rw [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      cases w with
      | inl m =>
        simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false, Finset.mem_filter, Finset.mem_univ, true_and, S₁]; rfl
      | inr i =>
        simp only [Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
          Sum.inr.injEq, exists_eq_right, false_or, Finset.mem_filter, Finset.mem_univ, true_and,
          S₂]; rfl
    have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
        (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; rintro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      obtain ⟨a, -, rfl⟩ := hx₁; obtain ⟨b, -, hab⟩ := hx₂; exact Sum.inl_ne_inr hab.symm
    rw [ncard_neighborSet, ← card_neighborFinset_eq_degree, heq,
      Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    exact card_caterpillar_inr k j
  refine ⟨⟨connected_caterpillarGraph k, isAcyclic_caterpillarGraph k⟩, fun v ↦ ?_, fun v ↦ ?_⟩
  · cases v with | inl m => exact Or.inl (hinl m) | inr j => exact Or.inr (hinr j)
  · cases v with | inl m => simp [hinl m] | inr j => simp [hinr j]

private lemma exists_fin_binaryTree {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : SimpleGraph (Fin n ⊕ Fin (n - 2)), IsBinaryTree G ⟨Sum.inl, Sum.inl_injective⟩ := by
  by_cases hn2 : n = 2
  · subst hn2
    let φ : Fin 2 ≃ Fin 2 ⊕ Fin (2 - 2) := (Equiv.sumEmpty (Fin 2) (Fin 0)).symm
    let G : SimpleGraph (Fin 2 ⊕ Fin (2 - 2)) := (pathGraph 2).comap φ.symm
    let hIso : G ≃g pathGraph 2 := ⟨φ.symm, fun {_ _} ↦ Iff.rfl⟩
    have hdeg1 : ∀ v : Fin 2, ((pathGraph 2).neighborSet v).ncard = 1 := fun v ↦ by
      fin_cases v
      · have hs : (pathGraph 2).neighborSet 0 = ({1} : Set (Fin 2)) := by
          ext x; fin_cases x <;> decide
        simp [hs]
      · have hs : (pathGraph 2).neighborSet 1 = ({0} : Set (Fin 2)) := by
          ext x; fin_cases x <;> decide
        simp [hs]
    have hbin2 : IsBinaryTree (pathGraph 2) ⟨id, Function.injective_id⟩ :=
      ⟨isTree_pathGraph.mpr (by decide), fun v ↦ Or.inl (hdeg1 v), fun v ↦ by simp [hdeg1 v]⟩
    refine ⟨G, (Iso.isBinaryTree_iff hIso ?_).mp hbin2⟩
    ext x; exact ⟨fun _ ↦ ⟨.inl x, ⟨x, rfl⟩, rfl⟩, fun _ ↦ ⟨x, rfl⟩⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    subst hk; exact ⟨caterpillarGraph k, isBinaryTree_caterpillarGraph k⟩

/-- Every finite boundary type `M` with `2 ≤ Fintype.card M` admits a binary tree on
`M ⊕ Fin (Fintype.card M - 2)` with boundary embedding `Sum.inl`. -/
theorem IsBinaryTree.exists_of_two_le_card (M : Type*) [Fintype M] (hM : 2 ≤ Fintype.card M) :
    ∃ G : SimpleGraph (M ⊕ Fin (Fintype.card M - 2)),
      IsBinaryTree G ⟨Sum.inl, Sum.inl_injective⟩ := by
  classical
  obtain ⟨G₀, hG₀⟩ := exists_fin_binaryTree hM
  let e : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  let φ : (M ⊕ Fin (Fintype.card M - 2)) ≃ (Fin (Fintype.card M) ⊕ Fin (Fintype.card M - 2)) :=
    Equiv.sumCongr e (Equiv.refl _)
  let G : SimpleGraph (M ⊕ Fin (Fintype.card M - 2)) := G₀.comap φ
  let hIso : G ≃g G₀ := ⟨φ, fun {_ _} ↦ Iff.rfl⟩
  refine ⟨G, (Iso.isBinaryTree_iff hIso ?_).mp hG₀⟩
  ext x; cases x with
  | inl a =>
    refine ⟨fun _ ↦ ⟨.inl (e.symm a), ⟨e.symm a, rfl⟩, ?_⟩, fun _ ↦ ⟨a, rfl⟩⟩
    change φ (.inl (e.symm a)) = .inl a; simp [φ]
  | inr j =>
    refine ⟨fun ⟨_, h⟩ ↦ False.elim (Sum.inl_ne_inr h), fun ⟨w, ⟨m, hm⟩, hw⟩ ↦ ?_⟩
    change φ w = .inr j at hw; rw [← hm] at hw; simp [φ] at hw

end Existence

/-! ### 2-Cuts of a Finite Set -/

section TwoCuts

/-- A *2-cut* of a finite set `M`: an unordered pair `{S, T}` of complementary nonempty subsets of
`M`. -/
def TwoCut (M : Type*) : Type _ :=
  {p : Sym2 (Finset M) // ∃ S T : Finset M,
    S.Nonempty ∧ T.Nonempty ∧ (∀ m : M, m ∈ T ↔ m ∉ S) ∧ p = s(S, T)}

/-- Decidable equality on `TwoCut M` induced by `[DecidableEq M]`. -/
instance instDecidableEqTwoCut {M : Type*} [DecidableEq M] :
    DecidableEq (TwoCut M) :=
  inferInstanceAs (DecidableEq {p : Sym2 (Finset M) // ∃ S T : Finset M,
    S.Nonempty ∧ T.Nonempty ∧ (∀ m : M, m ∈ T ↔ m ∉ S) ∧ p = s(S, T)})

/-- Canonical `Fintype` instance on `TwoCut M`. -/
noncomputable instance instFintypeTwoCut {M : Type*} [Fintype M] : Fintype (TwoCut M) := by
  classical
  exact Subtype.fintype _

namespace TwoCut
variable {M : Type*}

/-- Construct a `TwoCut M` from two nonempty complementary finsets `S` and `T`. -/
def mk (S T : Finset M) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : ∀ m : M, m ∈ T ↔ m ∉ S) : TwoCut M := ⟨s(S, T), S, T, hS, hT, hST, rfl⟩

/-- Construct a `TwoCut M` from a nonempty proper finset `S` and its nonempty complement `Sᶜ`. -/
def mk' [Fintype M] [DecidableEq M] (S : Finset M) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    TwoCut M :=
  TwoCut.mk S Sᶜ hS hSc (fun _ ↦ Finset.mem_compl)

@[ext] theorem ext {p q : TwoCut M} (h : p.1 = q.1) : p = q := Subtype.ext h

@[simp] theorem val_mk (S T : Finset M) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : ∀ m : M, m ∈ T ↔ m ∉ S) : (TwoCut.mk S T hS hT hST).1 = s(S, T) := rfl

@[simp] theorem val_mk' [Fintype M] [DecidableEq M] (S : Finset M) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    (TwoCut.mk' S hS hSc).1 = s(S, Sᶜ) := rfl

/-- Complementing the defining subset yields the same `TwoCut`. -/
theorem mk'_compl [Fintype M] [DecidableEq M] (S : Finset M) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) :
    TwoCut.mk' Sᶜ hSc (by simpa using hS) = TwoCut.mk' S hS hSc := by
  ext; simp [Sym2.eq_swap]

/-- Every `TwoCut M` arises from `TwoCut.mk' S hS hSc` when `[DecidableEq M]` is available. -/
theorem exists_compl_eq [Fintype M] [DecidableEq M] (p : TwoCut M) :
    ∃ (S : Finset M) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty), p = TwoCut.mk' S hS hSc := by
  rcases p with ⟨q, S, T, hS, hT, hST, rfl⟩
  have hTeq : T = Sᶜ := Finset.ext fun m ↦ (hST m).trans Finset.mem_compl.symm
  subst hTeq; exact ⟨S, hS, hT, rfl⟩

/-- Two elements `u, v : M` *cross* a 2-cut `p` if they lie in different parts of `p`. -/
def Crosses (p : TwoCut M) (u v : M) : Prop :=
  Sym2.lift ⟨fun S T : Finset M ↦ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S),
    fun _ _ ↦ propext or_comm⟩ p.1

/-- Definitional unfolding of `TwoCut.Crosses`. -/
theorem crosses_def (p : TwoCut M) (u v : M) :
    p.Crosses u v = Sym2.lift ⟨fun S T : Finset M ↦ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S),
      fun _ _ ↦ propext or_comm⟩ p.1 := rfl

theorem crosses_comm (p : TwoCut M) (u v : M) : p.Crosses u v ↔ p.Crosses v u := by
  rcases p with ⟨q, S, T, hS, hT, hST, rfl⟩; simp only [Crosses, Sym2.lift_mk]; tauto

/-- `TwoCut.Crosses` is symmetric in its two element arguments. -/
theorem Crosses.symm {p : TwoCut M} {u v : M} (h : p.Crosses u v) : p.Crosses v u :=
  (p.crosses_comm u v).mp h

@[simp] theorem not_crosses_self (p : TwoCut M) (u : M) : ¬p.Crosses u u := by
  rcases p with ⟨q, S, T, hS, hT, hST, rfl⟩
  simp only [Crosses, Sym2.lift_mk]; have h := hST u; tauto

@[simp, grind =] theorem crosses_mk (S T : Finset M) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : ∀ m : M, m ∈ T ↔ m ∉ S) (u v : M) :
    (TwoCut.mk S T hS hT hST).Crosses u v ↔ (u ∈ S ↔ v ∉ S) := by
  simp only [Crosses, val_mk, Sym2.lift_mk, hST u, hST v]; tauto

@[simp, grind =] theorem crosses_mk' [Fintype M] [DecidableEq M] (S : Finset M) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (u v : M) : (TwoCut.mk' S hS hSc).Crosses u v ↔ (u ∈ S ↔ v ∉ S) :=
  crosses_mk S Sᶜ hS hSc (fun _ ↦ Finset.mem_compl) u v

/-- An edge of the complete graph on `M` *crosses* a 2-cut `p` if its endpoints lie in different
parts of `p`. -/
def CrossesEdge (p : TwoCut M) (e : (⊤ : SimpleGraph M).edgeSet) : Prop :=
  Sym2.lift ⟨p.Crosses, fun _ _ ↦ propext (p.crosses_comm _ _)⟩ e.1

/-- Definitional unfolding of `TwoCut.CrossesEdge`. -/
theorem crossesEdge_def (p : TwoCut M) (e : (⊤ : SimpleGraph M).edgeSet) :
    p.CrossesEdge e = Sym2.lift ⟨p.Crosses, fun _ _ ↦ propext (p.crosses_comm _ _)⟩ e.1 := rfl

@[simp, grind =] theorem crossesEdge_mk (p : TwoCut M) {u v : M}
    (huv : s(u, v) ∈ (⊤ : SimpleGraph M).edgeSet) : p.CrossesEdge ⟨s(u, v), huv⟩ ↔ p.Crosses u v :=
  Iff.rfl

/-- Characterization of `TwoCut.CrossesEdge` in terms of endpoint pairs. -/
theorem crossesEdge_iff (p : TwoCut M) (e : (⊤ : SimpleGraph M).edgeSet) :
    p.CrossesEdge e ↔ ∀ x y : M, e.1 = s(x, y) → p.Crosses x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ u v =>
    refine ⟨fun h x y hxy ↦ ?_, fun h ↦ h u v rfl⟩
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h, (p.crosses_comm _ _).mp h]

end TwoCut

/-- The number of 2-cuts of an `n`-element finite type (`2 ≤ n`) is `2 ^ (n - 1) - 1`. -/
theorem card_twoCut {M : Type*} [Fintype M] (hM : 2 ≤ Fintype.card M) :
    Fintype.card (TwoCut M) = 2 ^ (Fintype.card M - 1) - 1 := by
  classical
  obtain ⟨m₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card M)
  let U : Finset M := Finset.univ.erase m₀
  let P := {S : Finset M // S.Nonempty ∧ m₀ ∉ S}
  have hflt : ∀ (S : Finset M) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty),
      Finset.univ.filter (fun m ↦ (TwoCut.mk' S hS hSc).Crosses m₀ m) =
        if m₀ ∈ S then Sᶜ else S := fun S hS hSc ↦ by ext m; split_ifs with hm <;> simp [hm]
  let toP : TwoCut M → P := fun p ↦ ⟨Finset.univ.filter (fun m ↦ p.Crosses m₀ m), by
    rcases p.exists_compl_eq with ⟨S, hS, hSc, rfl⟩
    rw [hflt S hS hSc]; split_ifs with hm
    exacts [⟨hSc, by simp [hm]⟩, ⟨hS, hm⟩]⟩
  let ofP : P → TwoCut M := fun S ↦ TwoCut.mk' S.1 S.2.1 ⟨m₀, Finset.mem_compl.mpr S.2.2⟩
  have e₁ : TwoCut M ≃ P :=
    { toFun := toP, invFun := ofP
      left_inv := fun p ↦ by
        rcases p.exists_compl_eq with ⟨S, hS, hSc, rfl⟩; apply TwoCut.ext
        have h1 : (toP (TwoCut.mk' S hS hSc)).1 = if m₀ ∈ S then Sᶜ else S := hflt S hS hSc
        change s((toP (TwoCut.mk' S hS hSc)).1, (toP (TwoCut.mk' S hS hSc)).1ᶜ) = s(S, Sᶜ)
        rw [h1]; split_ifs <;> simp [Sym2.eq_swap]
      right_inv := fun S ↦ by
        apply Subtype.ext; dsimp only [ofP, toP]
        rw [hflt S.1 S.2.1 ⟨m₀, Finset.mem_compl.mpr S.2.2⟩]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h S.2.2 }
  let e₂ : P ≃ ↥(U.powerset.erase ∅) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_erase.mpr
        ⟨S.2.1.ne_empty, Finset.mem_powerset.mpr
          (Finset.subset_erase.mpr ⟨Finset.subset_univ _, S.2.2⟩)⟩⟩
      invFun := fun S ↦
        ⟨S.1, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1,
          (Finset.subset_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2)).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset U), Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ]

/-- For `2 ≤ Fintype.card M`, there is at least one 2-cut of `M`. -/
theorem one_le_card_twoCut {M : Type*} [Fintype M] (hM : 2 ≤ Fintype.card M) :
    1 ≤ Fintype.card (TwoCut M) := by
  rw [card_twoCut hM]
  have h2 : 2 ≤ 2 ^ (Fintype.card M - 1) :=
    (Nat.pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  omega

end TwoCuts

/-! ### Fundamental Edge Cuts of a Binary Tree -/

section EdgeCuts

/-- The boundary elements lying on the `x`-side of `(x, y)` in `G`. -/
noncomputable def bridgeCutFinset {M V : Type*} [Finite M] (G : SimpleGraph V) (ι : M ↪ V)
    (x y : V) : Finset M := by
  classical
  let _ := Fintype.ofFinite M
  exact Finset.univ.filter fun m ↦ ι m ∈ G.bridgeReachSet x y

@[simp]
theorem mem_bridgeCutFinset {M V : Type*} [Finite M] {G : SimpleGraph V} {ι : M ↪ V}
    {x y : V} {m : M} : m ∈ bridgeCutFinset G ι x y ↔ ι m ∈ G.bridgeReachSet x y := by
  classical
  let _ := Fintype.ofFinite M
  simp [bridgeCutFinset]

private lemma bridgeCutFinset_nonempty_of_adj {M V : Type*} [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {x y : V} :
    (bridgeCutFinset G ι x y).Nonempty := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨m, hm⟩ := hx; exact ⟨m, mem_bridgeCutFinset.mpr (hm ▸ G.self_mem_bridgeReachSet x y)⟩
  · have hdeg3 : G.degree x = 3 := hG.degree_eq_three_of_notMem hx
    have hcard_er : 0 < ((G.neighborFinset x).erase y).card := by
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := y)
      rw [card_neighborFinset_eq_degree, hdeg3] at this; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
    rw [Finset.mem_erase, mem_neighborFinset] at hz
    have hzx_ne : z ≠ x := hz.2.ne'
    have hz_reach : z ∈ G.bridgeReachSet x y :=
      (hz.2.mem_bridgeReachSet_iff (fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, hyz⟩ | ⟨_, hzx⟩
        exacts [hz.1 hyz, hzx_ne hzx])).mp (G.self_mem_bridgeReachSet x y)
    have hnt : Nontrivial (G.bridgeReachSet x y) :=
      ⟨⟨x, G.self_mem_bridgeReachSet x y⟩, ⟨z, hz_reach⟩,
        fun heq ↦ hzx_ne (congrArg Subtype.val heq).symm⟩
    let H := G.induce (G.bridgeReachSet x y)
    obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂⟩ :=
      (hG.isTree.isTree_induce_bridgeReachSet x y).exists_ne_and_degree_eq_one
    have hex_ne : ∃ u : G.bridgeReachSet x y, u.1 ≠ x ∧ H.degree u = 1 :=
      if h1 : u₁.1 = x then ⟨u₂, fun h2 ↦ hu_ne (Subtype.ext (h1.trans h2.symm)), hu₂⟩
      else ⟨u₁, h1, hu₁⟩
    obtain ⟨u, hux, hu_deg⟩ := hex_ne
    have hsub : G.neighborSet u.1 ⊆ G.bridgeReachSet x y := fun w hw ↦ by
      by_contra hw'; exact hux (left_eq_of_mem_bridgeReachSet_of_notMem_of_adj u.2 hw' hw)
    have hG_deg : G.degree u.1 = 1 := by
      rw [← degree_induce_of_neighborSet_subset hsub]; exact hu_deg
    obtain ⟨m, hm⟩ := (hG.degree_eq_one_iff u.1).mp hG_deg
    exact ⟨m, mem_bridgeCutFinset.mpr (hm ▸ u.2)⟩

private lemma mem_bridgeCutFinset_swap_iff {M V : Type*} [Finite M]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {x y : V} (hxy : G.Adj x y)
    (m : M) : m ∈ bridgeCutFinset G ι y x ↔ m ∉ bridgeCutFinset G ι x y := by
  simp only [mem_bridgeCutFinset]
  exact hG.isTree.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hG.isTree.isBridge_of_adj hxy) (ι m)

section EdgeCutDefs
variable {M V : Type*} [Finite M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}

/-- The 2-cut of `M` induced by deleting an edge `e : G.edgeSet` of a binary tree `G`. -/
noncomputable def IsBinaryTree.edgeCut (hG : IsBinaryTree G ι) (e : G.edgeSet) : TwoCut M :=
  ⟨Sym2.lift ⟨fun x y ↦ s(bridgeCutFinset G ι x y, bridgeCutFinset G ι y x),
    fun _ _ ↦ Sym2.eq_swap⟩ e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ x y =>
      have hxy : G.Adj x y := he
      refine ⟨bridgeCutFinset G ι x y, bridgeCutFinset G ι y x, bridgeCutFinset_nonempty_of_adj hG,
        bridgeCutFinset_nonempty_of_adj hG, mem_bridgeCutFinset_swap_iff hG hxy, rfl⟩⟩

/-- Underlying unordered pair of an edge cut `hG.edgeCut ⟨s(x, y), hxy⟩`. -/
theorem IsBinaryTree.val_edgeCut_mk (hG : IsBinaryTree G ι) {x y : V} (hxy : G.Adj x y) :
    (hG.edgeCut ⟨s(x, y), hxy⟩).1 = s(bridgeCutFinset G ι x y, bridgeCutFinset G ι y x) := rfl

/-- `m₁` and `m₂` cross the edge cut `hG.edgeCut e` iff `e` lies on the unique path between `ι m₁`
and `ι m₂` in `G`. -/
theorem IsBinaryTree.crosses_edgeCut_iff_mem_edges_uniquePath (hG : IsBinaryTree G ι)
    (e : G.edgeSet) (m₁ m₂ : M) :
    (hG.edgeCut e).Crosses m₁ m₂ ↔ e.1 ∈ (hG.isTree.uniquePath (ι m₁) (ι m₂)).edges := by
  classical
  let _ := Fintype.ofFinite V
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ x y =>
    have hxy : G.Adj x y := he
    have hmk : hG.edgeCut ⟨s(x, y), hxy⟩ = TwoCut.mk (bridgeCutFinset G ι x y)
        (bridgeCutFinset G ι y x) (bridgeCutFinset_nonempty_of_adj hG)
        (bridgeCutFinset_nonempty_of_adj hG) (mem_bridgeCutFinset_swap_iff hG hxy) := rfl
    rw [hmk, TwoCut.crosses_mk, mem_bridgeCutFinset, mem_bridgeCutFinset,
      ← coe_edgeSide_eq_bridgeReachSet, Finset.mem_coe]
    have hcompl : (G.edgeSide x y)ᶜ = G.edgeSide y x :=
      (hG.isTree.isBridge_of_adj hxy).compl_edgeSide hG.isTree.connected.preconnected
    have hp := hG.isTree.uniquePath_isPath (ι m₁) (ι m₂)
    by_cases h1 : ι m₁ ∈ G.edgeSide x y
    · rw [hp.mem_edges_iff_notMem_edgeSide hG.isTree.isAcyclic h1]; simp [h1]
    · have h1' : ι m₁ ∈ G.edgeSide y x := hcompl ▸ Finset.mem_compl.mpr h1
      have hed : s(x, y) ∈ (hG.isTree.uniquePath (ι m₁) (ι m₂)).edges ↔ ι m₂ ∉ G.edgeSide y x := by
        rw [Sym2.eq_swap]; exact hp.mem_edges_iff_notMem_edgeSide hG.isTree.isAcyclic h1'
      have h2' : ι m₂ ∉ G.edgeSide y x ↔ ι m₂ ∈ G.edgeSide x y := by
        rw [← hcompl, Finset.mem_compl, not_not]
      change (ι m₁ ∈ G.edgeSide x y ↔ ι m₂ ∉ G.edgeSide x y) ↔
        s(x, y) ∈ (hG.isTree.uniquePath (ι m₁) (ι m₂)).edges
      rw [hed, h2']; simp [h1]

/-- An edge `f` of `K_M` crosses `hG.edgeCut e` iff `e` lies on the unique path between its
embedded endpoints. -/
theorem IsBinaryTree.crossesEdge_edgeCut_iff (hG : IsBinaryTree G ι)
    (e : G.edgeSet) (f : (⊤ : SimpleGraph M).edgeSet) :
    (hG.edgeCut e).CrossesEdge f ↔
      ∀ x y : M, f.1 = s(x, y) → e.1 ∈ (hG.isTree.uniquePath (ι x) (ι y)).edges := by
  rw [TwoCut.crossesEdge_iff]
  exact forall₂_congr fun x y ↦ imp_congr_right fun _ ↦
    hG.crosses_edgeCut_iff_mem_edges_uniquePath e x y

end EdgeCutDefs

private lemma bridgeReachSet_swap_subset_of_adj_mem {M V : Type*} {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {x₁ y₁ x₂ y₂ : V}
    (h₁ : G.Adj x₁ y₁) (hx₂ : x₂ ∈ G.bridgeReachSet x₁ y₁) (hy₁ : y₁ ∈ G.bridgeReachSet x₂ y₂) :
    G.bridgeReachSet y₁ x₁ ⊆ G.bridgeReachSet x₂ y₂ := by
  intro z hz
  have hbr₁ : G.IsBridge s(x₁, y₁) := hG.isTree.isBridge_of_adj h₁
  obtain ⟨p⟩ := mem_bridgeReachSet.mp hz
  let p' : G.Walk y₁ z := p.mapLe (deleteEdges_le _)
  have hp'_edges : s(y₁, x₁) ∉ p'.edges := fun hmem ↦ by
    rw [Walk.edges_mapLe_eq_edges] at hmem
    exact (deleteEdges_adj.mp (p.adj_of_mem_edges hmem)).2 (by rw [Sym2.eq_swap]; rfl)
  have hsupp : ∀ w ∈ p'.support, w ∈ G.bridgeReachSet y₁ x₁ := fun w hw ↦
    Walk.mem_bridgeReachSet_of_mem_support_of_notMem_edges
      (G.self_mem_bridgeReachSet y₁ x₁) hp'_edges hw
  have havoid : s(x₂, y₂) ∉ p'.edges := fun hmem ↦ Set.disjoint_left.mp
    hbr₁.disjoint_bridgeReachSet hx₂ (hsupp x₂ (Walk.fst_mem_support_of_mem_edges p' hmem))
  exact mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hy₁).trans
    (p'.toDeleteEdge s(x₂, y₂) havoid).reachable)

private lemma card_induce_inter_bridgeReachSet_contradiction {M V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {x₁ y₁ x₂ y₂ : V} (hx₁_mem : x₁ ∈ G.bridgeReachSet x₁ y₁ ∩ G.bridgeReachSet x₂ y₂)
    (hno_leaf : ∀ v ∈ G.bridgeReachSet x₁ y₁ ∩ G.bridgeReachSet x₂ y₂, v ∉ Set.range ι) :
    False := by
  classical
  let _ := Fintype.ofFinite V
  let U : Set V := G.bridgeReachSet x₁ y₁ ∩ G.bridgeReachSet x₂ y₂
  let H := G.induce U
  have hU_nonempty : Nonempty U := ⟨⟨x₁, hx₁_mem⟩⟩
  have he_le : H.edgeFinset.card + 1 ≤ Fintype.card U := by
    have h := (hG.isTree.isAcyclic.induce U).ncard_edgeSet_add_one_le_card
    rwa [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h
  have hsum_ub : ∑ v : U, H.degree v + 2 ≤ 2 * Fintype.card U := by
    rw [H.sum_degrees_eq_twice_card_edges]; omega
  have hdeg_lb : ∀ v : U,
      3 ≤ H.degree v + (if v.1 = x₁ then 1 else 0) + (if v.1 = x₂ then 1 else 0) := by
    intro v
    have hG3 : G.degree v.1 = 3 := hG.degree_eq_three_of_notMem (hno_leaf v.1 v.2)
    let S₁ : Finset V := (H.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      (if v.1 = x₁ then {y₁} else ∅)
    let S₂ : Finset V := if v.1 = x₂ then {y₂} else ∅
    have hsub : G.neighborFinset v.1 ⊆ S₁ ∪ S₂ := fun w hw ↦ by
      rw [mem_neighborFinset] at hw; by_cases hwU : w ∈ U
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨⟨w, hwU⟩, (mem_neighborFinset H v ⟨w, hwU⟩).mpr hw, rfl⟩))
      · rcases not_and_or.mp hwU with hw₁ | hw₂
        · obtain ⟨hvx, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj v.2.1 hw₁ hw
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [hvx]))
        · obtain ⟨hvx, rfl⟩ := eq_of_mem_bridgeReachSet_of_notMem_of_adj v.2.2 hw₂ hw
          exact Finset.mem_union_right _ (by simp [S₂, hvx])
    have h1 : S₁.card ≤ H.degree v + (if v.1 = x₁ then 1 else 0) := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_map, card_neighborFinset_eq_degree]; split_ifs <;> simp
    have h2 : S₂.card ≤ if v.1 = x₂ then 1 else 0 := by simp only [S₂]; split_ifs <;> simp
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    rw [card_neighborFinset_eq_degree, hG3] at hcard; omega
  have hsum_ind : ∀ x : V, ∑ v : U, (if v.1 = x then 1 else 0) ≤ 1 := fun x ↦ by
    rw [Finset.sum_boole]; exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
  have hsum_lb : 3 * Fintype.card U ≤
      ∑ v : U, H.degree v + ∑ v : U, (if v.1 = x₁ then 1 else 0) +
        ∑ v : U, (if v.1 = x₂ then 1 else 0) := by
    calc 3 * Fintype.card U = ∑ _v : U, 3 := by simp [mul_comm]
      _ ≤ ∑ v : U, (H.degree v + (if v.1 = x₁ then 1 else 0) + (if v.1 = x₂ then 1 else 0)) :=
        Finset.sum_le_sum fun v _ ↦ hdeg_lb v
      _ = _ := by simp [Finset.sum_add_distrib]
  have hx1 := hsum_ind x₁; have hx2 := hsum_ind x₂
  have hpos : 1 ≤ Fintype.card U := Fintype.card_pos
  omega

private lemma edgeCut_eq_contradiction {M V : Type*} [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {a₁ b₁ a₂ b₂ : V}
    (h₁ : G.Adj a₁ b₁) (h₂ : G.Adj a₂ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    (ha₂ : a₂ ∈ G.bridgeReachSet a₁ b₁) (ha₁ : a₁ ∈ G.bridgeReachSet a₂ b₂)
    (hcut : hG.edgeCut ⟨s(a₁, b₁), h₁⟩ = hG.edgeCut ⟨s(a₂, b₂), h₂⟩) : False := by
  have hb₂ : b₂ ∈ G.bridgeReachSet a₁ b₁ := (h₂.mem_bridgeReachSet_iff hne.symm).mp ha₂
  obtain ⟨m₂, hm₂⟩ := bridgeCutFinset_nonempty_of_adj hG (x := b₂) (y := a₂)
  rw [mem_bridgeCutFinset] at hm₂
  have hm₂_a₁ : ι m₂ ∈ G.bridgeReachSet a₁ b₁ :=
    bridgeReachSet_swap_subset_of_adj_mem hG h₂ ha₁ hb₂ hm₂
  have hm₂_not : ι m₂ ∉ G.bridgeReachSet a₂ b₂ :=
    Set.disjoint_left.mp (hG.isTree.isBridge_of_adj h₂).disjoint_bridgeReachSet.symm hm₂
  have hS : s(bridgeCutFinset G ι a₁ b₁, bridgeCutFinset G ι b₁ a₁) =
      s(bridgeCutFinset G ι a₂ b₂, bridgeCutFinset G ι b₂ a₂) := by
    simpa [IsBinaryTree.val_edgeCut_mk] using congrArg Subtype.val hcut
  have hS_ne : bridgeCutFinset G ι a₁ b₁ ≠ bridgeCutFinset G ι a₂ b₂ := fun heq ↦
    hm₂_not (mem_bridgeCutFinset.mp (heq ▸ mem_bridgeCutFinset.mpr hm₂_a₁))
  have hS_compl : bridgeCutFinset G ι a₁ b₁ = bridgeCutFinset G ι b₂ a₂ :=
    (Sym2.eq_iff.mp hS).resolve_left (fun h ↦ hS_ne h.1) |>.1
  refine card_induce_inter_bridgeReachSet_contradiction hG
    ⟨G.self_mem_bridgeReachSet a₁ b₁, ha₁⟩ fun v hv hleaf ↦ ?_
  obtain ⟨m, rfl⟩ := hleaf
  have h1 : m ∈ bridgeCutFinset G ι a₁ b₁ := mem_bridgeCutFinset.mpr hv.1
  rw [hS_compl] at h1
  exact (mem_bridgeCutFinset_swap_iff hG h₂ m).mp h1 (mem_bridgeCutFinset.mpr hv.2)

/-- Distinct edges of a binary tree induce distinct 2-cuts of `M`. -/
theorem IsBinaryTree.edgeCut_injective {M V : Type*} [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) :
    Function.Injective hG.edgeCut := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcut
  induction e₁ using Sym2.inductionOn with | _ x₁ y₁ =>
  induction e₂ using Sym2.inductionOn with | _ x₂ y₂ =>
    by_contra hne
    have hne' : s(x₁, y₁) ≠ s(x₂, y₂) := fun h ↦ hne (Subtype.ext h)
    have hswap : ∀ {a b : V} (hab : G.Adj a b),
        (hG.edgeCut ⟨s(a, b), hab⟩).1 = (hG.edgeCut ⟨s(b, a), hab.symm⟩).1 := fun hab ↦ by
      rw [hG.val_edgeCut_mk hab, hG.val_edgeCut_mk hab.symm, Sym2.eq_swap]
    have key : ∀ a₁ b₁ a₂ b₂ : V, (ha₁ : G.Adj a₁ b₁) → (ha₂ : G.Adj a₂ b₂) →
        s(a₁, b₁) ≠ s(a₂, b₂) → hG.edgeCut ⟨s(a₁, b₁), ha₁⟩ = hG.edgeCut ⟨s(a₂, b₂), ha₂⟩ →
        a₂ ∈ G.bridgeReachSet a₁ b₁ → False := by
      intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne_ab hcut_ab ha₂_mem
      rcases hG.isTree.connected.preconnected.mem_bridgeReachSet_or_swap a₂ b₂ a₁ with hx₁ | hx₁
      · exact edgeCut_eq_contradiction hG ha₁ ha₂ hne_ab ha₂_mem hx₁ hcut_ab
      · have hne_ab' : s(a₁, b₁) ≠ s(b₂, a₂) := by rwa [Sym2.eq_swap (a := b₂)]
        have hb₂_mem : b₂ ∈ G.bridgeReachSet a₁ b₁ :=
          (ha₂.mem_bridgeReachSet_iff hne_ab.symm).mp ha₂_mem
        have hcut_ab' : hG.edgeCut ⟨s(a₁, b₁), ha₁⟩ = hG.edgeCut ⟨s(b₂, a₂), ha₂.symm⟩ :=
          TwoCut.ext ((congrArg Subtype.val hcut_ab).trans (hswap ha₂))
        exact edgeCut_eq_contradiction hG ha₁ ha₂.symm hne_ab' hb₂_mem hx₁ hcut_ab'
    rcases hG.isTree.connected.preconnected.mem_bridgeReachSet_or_swap x₁ y₁ x₂ with hx₂ | hx₂
    · exact key x₁ y₁ x₂ y₂ he₁ he₂ hne' hcut hx₂
    · have hne2 : s(y₁, x₁) ≠ s(x₂, y₂) := by rwa [Sym2.eq_swap (a := y₁)]
      have hcut2 : hG.edgeCut ⟨s(y₁, x₁), he₁.symm⟩ = hG.edgeCut ⟨s(x₂, y₂), he₂⟩ :=
        TwoCut.ext ((hswap he₁).symm.trans (congrArg Subtype.val hcut))
      exact key y₁ x₁ x₂ y₂ he₁.symm he₂ hne2 hcut2 hx₂

/-- Every boundary vertex `ι m` of a binary tree is incident to a unique edge `e : G.edgeSet`. -/
theorem IsBinaryTree.existsUnique_mem_edge {M V : Type*} [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) (m : M) :
    ∃! e : G.edgeSet, ι m ∈ e.1 := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨u, hmu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m)
  refine ⟨⟨s(ι m, u), hmu⟩, Sym2.mem_mk_left _ _, fun e' he' ↦ ?_⟩
  rcases e' with ⟨e', he'_mem⟩
  induction e' using Sym2.inductionOn with | _ a b =>
    have hab : G.Adj a b := he'_mem
    rcases Sym2.mem_iff.mp he' with rfl | rfl
    · exact Subtype.ext (congrArg (Sym2.mk (ι m)) (huniq b hab))
    · exact Subtype.ext (Sym2.eq_swap.trans (congrArg (Sym2.mk (ι m)) (huniq a hab.symm)))

/-- Crossing the edge cut of the unique edge incident to `ι m` characterizes separation of `m` from
every other element of `M`. -/
theorem IsBinaryTree.crosses_edgeCut_of_mem_edge {M V : Type*} [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {m : M} {e : G.edgeSet}
    (he : ι m ∈ e.1) (m₁ m₂ : M) :
    (hG.edgeCut e).Crosses m₁ m₂ ↔ (m₁ = m ∧ m₂ ≠ m) ∨ (m₂ = m ∧ m₁ ≠ m) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨_, _, he₀_uniq⟩ := hG.existsUnique_mem_edge m
  obtain ⟨u, hmu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m)
  have he_eq : e = ⟨s(ι m, u), hmu⟩ :=
    (he₀_uniq e he).trans (he₀_uniq ⟨s(ι m, u), hmu⟩ (Sym2.mem_mk_left _ _)).symm
  subst he_eq
  have hmk : hG.edgeCut ⟨s(ι m, u), hmu⟩ = TwoCut.mk (bridgeCutFinset G ι (ι m) u)
      (bridgeCutFinset G ι u (ι m)) (bridgeCutFinset_nonempty_of_adj hG)
      (bridgeCutFinset_nonempty_of_adj hG) (mem_bridgeCutFinset_swap_iff hG hmu) := rfl
  rw [hmk, TwoCut.crosses_mk]
  have hside : G.bridgeReachSet (ι m) u = {ι m} := by
    rw [← coe_edgeSide_eq_bridgeReachSet, edgeSide_eq_singleton huniq, Finset.coe_singleton]
  have hcut : bridgeCutFinset G ι (ι m) u = {m} := by
    ext k; simp only [mem_bridgeCutFinset, hside, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ι.injective.eq_iff
  rw [hcut]; simp only [Finset.mem_singleton]; tauto

/-- For every `m : M`, there is a unique edge `e : G.edgeSet` incident to `ι m`, and its edge cut
separates `m` from `M \ {m}`. -/
theorem IsBinaryTree.existsUnique_edge_of_mem {M V : Type*} [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) (m : M) :
    ∃ e : G.edgeSet, ι m ∈ e.1 ∧ (∀ e' : G.edgeSet, ι m ∈ e'.1 → e' = e) ∧
      ∀ m₁ m₂ : M, (hG.edgeCut e).Crosses m₁ m₂ ↔ (m₁ = m ∧ m₂ ≠ m) ∨ (m₂ = m ∧ m₁ ≠ m) := by
  obtain ⟨e, he, huniq⟩ := hG.existsUnique_mem_edge m
  exact ⟨e, he, huniq, fun m₁ m₂ ↦ hG.crosses_edgeCut_of_mem_edge he m₁ m₂⟩

end EdgeCuts

/-! ### Moustaches and Pruning -/

section Moustaches

/-- A *moustache* of `(G, ι)` at an internal vertex `u` is a pair of distinct boundary elements
`m₁ ≠ m₂` whose images `ι m₁`, `ι m₂` are adjacent to a degree-`3` vertex `u`. -/
def IsMoustache {M V : Type*} (G : SimpleGraph V) (ι : M ↪ V)
    (u : V) (m₁ m₂ : M) : Prop :=
  m₁ ≠ m₂ ∧ (G.neighborSet u).ncard = 3 ∧ G.Adj (ι m₁) u ∧ G.Adj (ι m₂) u

/-- Definitional unfolding of `SimpleGraph.IsMoustache`. -/
theorem isMoustache_def {M V : Type*} (G : SimpleGraph V) (ι : M ↪ V)
    (u : V) (m₁ m₂ : M) :
    IsMoustache G ι u m₁ m₂ =
      (m₁ ≠ m₂ ∧ (G.neighborSet u).ncard = 3 ∧ G.Adj (ι m₁) u ∧ G.Adj (ι m₂) u) := rfl

@[simp, grind =]
theorem isMoustache_iff {M V : Type*} {G : SimpleGraph V} {ι : M ↪ V}
    {u : V} {m₁ m₂ : M} :
    IsMoustache G ι u m₁ m₂ ↔
      m₁ ≠ m₂ ∧ (G.neighborSet u).ncard = 3 ∧ G.Adj (ι m₁) u ∧ G.Adj (ι m₂) u := Iff.rfl

variable {M V : Type*}

/-- The two boundary vertices of a moustache are distinct. -/
theorem IsMoustache.ne {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) : m₁ ≠ m₂ := hm.1

/-- The center vertex `u` of a moustache has neighbor-set cardinality `3`. -/
theorem IsMoustache.ncard_neighborSet {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) : (G.neighborSet u).ncard = 3 := hm.2.1

/-- The left leaf `ι m₁` of a moustache is adjacent to `u`. -/
theorem IsMoustache.adj_left {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) : G.Adj (ι m₁) u := hm.2.2.1

/-- The right leaf `ι m₂` of a moustache is adjacent to `u`. -/
theorem IsMoustache.adj_right {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) : G.Adj (ι m₂) u := hm.2.2.2

/-- Symmetry of a moustache in its two boundary vertices. -/
theorem IsMoustache.symm {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) : IsMoustache G ι u m₂ m₁ :=
  ⟨hm.1.symm, hm.2.1, hm.2.2.2, hm.2.2.1⟩

/-- In a binary tree, the center vertex `u` of a moustache does not lie in the boundary range. -/
theorem IsMoustache.notMem_range {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    u ∉ Set.range ι := fun hu ↦ by
  have h1 := hG.ncard_neighborSet_eq_one_of_mem hu; have h3 := hm.ncard_neighborSet; omega

/-- Any finite binary tree admitting a moustache has at least `3` boundary elements. -/
theorem IsMoustache.three_le_card [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    3 ≤ Fintype.card M := by
  classical
  let _ := Fintype.ofFinite V
  have hlt : G.degree u < Fintype.card V := G.degree_lt_card_verts u
  have h3 : G.degree u = 3 := by simpa [ncard_neighborSet] using hm.ncard_neighborSet
  have hv := hG.card_verts_add_two; omega

/-- Moustaches centered at distinct vertices have disjoint boundary pairs. -/
theorem IsBinaryTree.disjoint_pairs_of_isMoustache_ne [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u₁ u₂ : V} {m₁ m₁' m₂ m₂' : M} (hne : u₁ ≠ u₂)
    (hm₁ : IsMoustache G ι u₁ m₁ m₁') (hm₂ : IsMoustache G ι u₂ m₂ m₂') :
    m₁ ≠ m₂ ∧ m₁ ≠ m₂' ∧ m₁' ≠ m₂ ∧ m₁' ≠ m₂' := by
  classical
  let _ := Fintype.ofFinite V
  have huniq : ∀ {m : M} {v₁ v₂ : V}, G.Adj (ι m) v₁ → G.Adj (ι m) v₂ → v₁ = v₂ := by
    intro m v₁ v₂ hv₁ hv₂
    obtain ⟨w, -, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m)
    exact (hw v₁ hv₁).trans (hw v₂ hv₂).symm
  refine ⟨fun h ↦ hne (huniq hm₁.adj_left (h ▸ hm₂.adj_left)),
    fun h ↦ hne (huniq hm₁.adj_left (h ▸ hm₂.adj_right)),
    fun h ↦ hne (huniq hm₁.adj_right (h ▸ hm₂.adj_left)),
    fun h ↦ hne (huniq hm₁.adj_right (h ▸ hm₂.adj_right))⟩

private lemma notMem_support_of_isPath_of_degree_eq_one {G : SimpleGraph V}
    {x a b : V} [Fintype (G.neighborSet x)] (hx : G.degree x = 1)
    (hxa : x ≠ a) (hxb : x ≠ b) {p : G.Walk a b} (hp : p.IsPath) : x ∉ p.support := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton]; exact hxa
  | @cons u c b hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons]; rintro (rfl | hmem)
    · exact hxa rfl
    · by_cases hxc : x = c
      · subst hxc
        cases q with
        | nil => exact hxb rfl
        | @cons x d b hadj₂ q₂ =>
          obtain ⟨w, -, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
          have hnodup := hp.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 (List.mem_cons_of_mem x
            (((huniq u hadj.symm).trans (huniq d hadj₂).symm) ▸ Walk.start_mem_support q₂))
      · exact ih hxc hxb hp.of_cons hmem

private lemma isMoustache_of_ncard_induce_internal_le_one [Finite V] {G : SimpleGraph V}
    {ι : M ↪ V} (hG : IsBinaryTree G ι) (u : ↥(Set.range ι)ᶜ)
    (hu : ((G.induce (Set.range ι)ᶜ).neighborSet u).ncard ≤ 1) :
    ∃ m₁ m₂ : M, IsMoustache G ι u.1 m₁ m₂ := by
  classical
  let _ := Fintype.ofFinite V
  let H := G.induce (Set.range ι)ᶜ
  let S := (G.neighborFinset u.1).filter (fun w ↦ w ∈ Set.range ι)
  let T := (G.neighborFinset u.1).filter (fun w ↦ w ∉ Set.range ι)
  have hpart : S.card + T.card = G.degree u.1 := by
    rw [← card_neighborFinset_eq_degree]; exact Finset.card_filter_add_card_filter_not _
  have hT_le : T.card ≤ H.degree u :=
    Finset.card_le_card_of_injOn (fun a ↦ if ha : a ∈ (Set.range ι)ᶜ then ⟨a, ha⟩ else u)
      (fun a ha ↦ by
        have ha' := Finset.mem_filter.mp ha; have hac : a ∈ (Set.range ι)ᶜ := ha'.2
        simp only [hac, ↓reduceDIte, Finset.mem_coe, mem_neighborFinset]
        exact (mem_neighborFinset G u.1 a).mp ha'.1)
      (fun a ha b hb hab ↦ by
        have hac : a ∈ (Set.range ι)ᶜ := (Finset.mem_filter.mp ha).2
        have hbc : b ∈ (Set.range ι)ᶜ := (Finset.mem_filter.mp hb).2
        simp only [hac, hbc, ↓reduceDIte] at hab; exact congrArg Subtype.val hab)
  have hG3 : G.degree u.1 = 3 := hG.degree_eq_three_of_notMem u.2
  have hH_le : H.degree u ≤ 1 := by simpa [ncard_neighborSet] using hu
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rw [Finset.mem_filter, mem_neighborFinset] at hv₁ hv₂
  obtain ⟨m₁, rfl⟩ := hv₁.2; obtain ⟨m₂, rfl⟩ := hv₂.2
  refine ⟨m₁, m₂, fun h ↦ hne (congrArg ι h), ?_, hv₁.1.symm, hv₂.1.symm⟩
  simpa [ncard_neighborSet] using hG3

private lemma card_internal_verts [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) :
    Nat.card ↥(Set.range ι)ᶜ = Fintype.card M - 2 := by
  classical
  let _ := Fintype.ofFinite V
  let B : Finset V := Finset.univ.map ι
  let e : ↥(Set.range ι)ᶜ ≃ ↥Bᶜ :=
    { toFun := fun v ↦ ⟨v.1, Finset.mem_compl.mpr fun hm ↦ v.2 (by simpa [B] using hm)⟩
      invFun := fun v ↦ ⟨v.1, fun hm ↦ (Finset.mem_compl.mp v.2) (by simpa [B] using hm)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heq : Nat.card ↥(Set.range ι)ᶜ = Bᶜ.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe]
  have hcompl := Finset.card_add_card_compl B; have hBcard : B.card = Fintype.card M := by simp [B]
  have hv := hG.card_verts_add_two; omega

/-- Every finite binary tree with at least `3` boundary elements has at least one moustache. -/
theorem IsBinaryTree.exists_moustache [Fintype M] [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) (hM : 3 ≤ Fintype.card M) :
    ∃ (u : V) (m₁ m₂ : M), IsMoustache G ι u m₁ m₂ := by
  classical
  let _ := Fintype.ofFinite V
  have hcard : 1 ≤ Fintype.card ↥(Set.range ι)ᶜ := by
    have h := card_internal_verts hG; rw [Nat.card_eq_fintype_card] at h; omega
  have : Nonempty ↥(Set.range ι)ᶜ := Fintype.card_pos_iff.mp hcard
  obtain ⟨u, hu⟩ := (hG.isTree.isAcyclic.induce (Set.range ι)ᶜ).exists_degree_le_one
  obtain ⟨m₁, m₂, hm⟩ :=
    isMoustache_of_ncard_induce_internal_le_one hG u (by simpa [ncard_neighborSet] using hu)
  exact ⟨u.1, m₁, m₂, hm⟩

/-- Every finite binary tree with at least `4` boundary elements has two moustaches centered at
distinct internal vertices. -/
theorem IsBinaryTree.exists_two_disjoint_moustaches [Fintype M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) (hM : 4 ≤ Fintype.card M) :
    ∃ (u₁ : V) (m₁ m₁' : M) (u₂ : V) (m₂ m₂' : M),
      u₁ ≠ u₂ ∧ IsMoustache G ι u₁ m₁ m₁' ∧ IsMoustache G ι u₂ m₂ m₂' := by
  classical
  let _ := Fintype.ofFinite V
  have hcard : 2 ≤ Fintype.card ↥(Set.range ι)ᶜ := by
    have h := card_internal_verts hG; rw [Nat.card_eq_fintype_card] at h; omega
  have : Nontrivial ↥(Set.range ι)ᶜ := Fintype.one_lt_card_iff_nontrivial.mp hcard
  let H := G.induce (Set.range ι)ᶜ
  have hH_conn : H.Connected := ⟨fun a b ↦ by
    let p := hG.isTree.uniquePath a.1 b.1
    have hsupp : ∀ z ∈ p.support, z ∈ (Set.range ι)ᶜ := fun z hz hzm ↦
      notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_of_mem hzm)
        (fun (h : z = a.1) ↦ a.2 (h ▸ hzm)) (fun (h : z = b.1) ↦ b.2 (h ▸ hzm))
        (hG.isTree.uniquePath_isPath a.1 b.1) hz
    exact ⟨p.induce (Set.range ι)ᶜ hsupp⟩⟩
  obtain ⟨u₁, u₂, hu_ne, hu₁, hu₂⟩ :=
    (⟨hH_conn, hG.isTree.isAcyclic.induce _⟩ : H.IsTree).exists_ne_and_degree_eq_one
  obtain ⟨m₁, m₁', hm₁⟩ :=
    isMoustache_of_ncard_induce_internal_le_one hG u₁ (by rw [ncard_neighborSet]; convert hu₁.le)
  obtain ⟨m₂, m₂', hm₂⟩ :=
    isMoustache_of_ncard_induce_internal_le_one hG u₂ (by rw [ncard_neighborSet]; convert hu₂.le)
  exact ⟨u₁.1, m₁, m₁', u₂.1, m₂, m₂', fun h ↦ hu_ne (Subtype.ext h), hm₁, hm₂⟩

/-! #### Moustache Pruning -/

/-- The boundary embedding obtained by pruning a moustache `(u, m₁, m₂)`, replacing `m₁` and `m₂`
by the new leaf `u` (indexed by `Sum.inr ()`). -/
def IsBinaryTree.pruneEmb {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    ({m : M // m ≠ m₁ ∧ m ≠ m₂} ⊕ Unit) ↪ {v : V // v ≠ ι m₁ ∧ v ≠ ι m₂} where
  toFun
    | .inl m => ⟨ι m.1, fun h ↦ m.2.1 (ι.injective h), fun h ↦ m.2.2 (ι.injective h)⟩
    | .inr () => ⟨u, hm.adj_left.ne', hm.adj_right.ne'⟩
  inj' a b hab := by
    cases a with
    | inl ma => cases b with
      | inl mb => exact congrArg Sum.inl (Subtype.ext (ι.injective (congrArg Subtype.val hab)))
      | inr _ => exact False.elim (hm.notMem_range hG ⟨ma.1, congrArg Subtype.val hab⟩)
    | inr _ => cases b with
      | inl mb => exact False.elim (hm.notMem_range hG ⟨mb.1, (congrArg Subtype.val hab).symm⟩)
      | inr _ => rfl

@[simp] theorem IsBinaryTree.pruneEmb_inl {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) (m : {m : M // m ≠ m₁ ∧ m ≠ m₂}) :
    (hG.pruneEmb hm (.inl m)).1 = ι m.1 := rfl

@[simp] theorem IsBinaryTree.pruneEmb_inr {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι)
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    (hG.pruneEmb hm (.inr ())).1 = u := rfl

/-- Pruning two distinct boundary elements `m₁ ≠ m₂` and adding one replacement leaf decreases the
boundary cardinality by `1`. -/
theorem card_prune_boundary [Fintype M] [DecidableEq M] {m₁ m₂ : M} (hm : m₁ ≠ m₂) :
    Fintype.card ({m : M // m ≠ m₁ ∧ m ≠ m₂} ⊕ Unit) = Fintype.card M - 1 := by
  let S : Finset M := {m₁, m₂}
  have hScard : S.card = 2 := Finset.card_pair hm
  let e : {m : M // m ≠ m₁ ∧ m ≠ m₂} ≃ ↥Sᶜ :=
    { toFun := fun m ↦ ⟨m.1, Finset.mem_compl.mpr (by simpa [S, not_or] using m.2)⟩
      invFun := fun m ↦ ⟨m.1, by simpa [S, not_or] using Finset.mem_compl.mp m.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heq : Fintype.card {m : M // m ≠ m₁ ∧ m ≠ m₂} = Sᶜ.card := by
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hcompl := Finset.card_add_card_compl S
  rw [Fintype.card_sum, Fintype.card_unique (α := Unit), heq]; omega

/-- Pruning a moustache `(u, m₁, m₂)` leaves an induced tree on `{v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}`.
-/
theorem IsBinaryTree.isTree_prune_moustache [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).IsTree := by
  classical
  let _ := Fintype.ofFinite V
  let V' : Set V := {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}
  have : Nonempty V' := ⟨⟨u, hm.adj_left.ne', hm.adj_right.ne'⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, hG.isTree.isAcyclic.induce V'⟩
  let p := hG.isTree.uniquePath a.1 b.1
  have hsupp : ∀ z ∈ p.support, z ∈ V' := fun z hz ↦
    ⟨fun h1 ↦ notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₁)
        a.2.1.symm b.2.1.symm (hG.isTree.uniquePath_isPath a.1 b.1) (h1 ▸ hz),
     fun h2 ↦ notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m₂)
        a.2.2.symm b.2.2.symm (hG.isTree.uniquePath_isPath a.1 b.1) (h2 ▸ hz)⟩
  exact ⟨p.induce V' hsupp⟩

/-- Pruning a moustache `(u, m₁, m₂)` from a binary tree `(G, ι)` yields a binary tree on
`{v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}` with boundary embedding `hG.pruneEmb hm`. -/
theorem IsBinaryTree.prune_moustache [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    IsBinaryTree (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}) (hG.pruneEmb hm) := by
  classical
  let _ := Fintype.ofFinite V
  let V' : Set V := {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}; let G' := G.induce V'
  have hdeg_u : ∀ v : V', v.1 = u → G'.degree v = 1 := fun v hvu ↦ by
    have hmap : (G'.neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ =
        G.neighborFinset u \ {ι m₁, ι m₂} := by
      ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨w', hw'⟩, hadj, rfl⟩
        change G.Adj v.1 w' at hadj
        exact ⟨hvu ▸ hadj, not_or.mpr hw'⟩
      · rintro ⟨hadj, hnot⟩
        refine ⟨⟨w, not_or.mp hnot⟩, ?_, rfl⟩
        change G.Adj v.1 w; rw [hvu]; exact hadj
    have hsub : {ι m₁, ι m₂} ⊆ G.neighborFinset u := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      exacts [(mem_neighborFinset G u _).mpr hm.adj_left.symm,
        (mem_neighborFinset G u _).mpr hm.adj_right.symm]
    have hpair : ({ι m₁, ι m₂} : Finset V).card = 2 :=
      Finset.card_pair (fun h ↦ hm.ne (ι.injective h))
    have h3 : G.degree u = 3 := by simpa [ncard_neighborSet] using hm.ncard_neighborSet
    rw [← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
      hmap, Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, h3, hpair]
  have hdeg_ne : ∀ v : V', v.1 ≠ u → G'.degree v = G.degree v.1 := fun v hvu ↦
    degree_induce_of_neighborSet_subset fun w hw ↦
      ⟨fun h1 ↦ hvu ((degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m₁)).unique
          (h1 ▸ hw.symm) hm.adj_left),
       fun h2 ↦ hvu ((degree_eq_one_iff_existsUnique_adj.mp (hG.degree_eq_one_apply m₂)).unique
          (h2 ▸ hw.symm) hm.adj_right)⟩
  have hrange : ∀ v : V', v ∈ Set.range (hG.pruneEmb hm) ↔ v.1 = u ∨ v.1 ∈ Set.range ι := fun v ↦ by
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
    · cases a with
      | inl m => exact Or.inr ⟨m.1, by simp [← ha]⟩
      | inr x => cases x; exact Or.inl (by simp [← ha])
    · rintro (hvu | ⟨m, hm_eq⟩)
      · exact ⟨.inr (), Subtype.ext hvu.symm⟩
      · exact ⟨.inl ⟨m, fun h ↦ v.2.1 (hm_eq.symm.trans (congrArg ι h)),
          fun h ↦ v.2.2 (hm_eq.symm.trans (congrArg ι h))⟩, Subtype.ext hm_eq⟩
  refine ⟨hG.isTree_prune_moustache hm, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hvu : v.1 = u
    · left; rw [ncard_neighborSet]; convert hdeg_u v hvu
    · rw [ncard_neighborSet]; convert (hdeg_ne v hvu ▸ hG.degree_eq_one_or_three v.1)
  · rw [ncard_neighborSet, hrange v]
    by_cases hvu : v.1 = u
    · have hd : (G.induce {v | v ≠ ι m₁ ∧ v ≠ ι m₂}).degree v = 1 := by convert hdeg_u v hvu
      simp [hvu, hd]
    · have hd : (G.induce {v | v ≠ ι m₁ ∧ v ≠ ι m₂}).degree v = G.degree v.1 := by
        convert hdeg_ne v hvu
      rw [hd, hG.degree_eq_one_iff]; simp [hvu]

/-- Mapping any path in the pruned tree back into `G` recovers the unique path in `G`. -/
theorem IsBinaryTree.map_uniquePath_prune {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (_hm : IsMoustache G ι u m₁ m₂)
    {hT' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).IsTree}
    (a b : {v : V // v ≠ ι m₁ ∧ v ≠ ι m₂}) :
    (hT'.uniquePath a b).map
        (Embedding.induce (G := G) {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).toHom =
      hG.isTree.uniquePath a.1 b.1 :=
  hG.isTree.uniquePath_eq_of_isPath ((hT'.uniquePath_isPath a b).map Subtype.val_injective)

/-- An edge of the pruned tree lies on `uniquePath` in the pruned tree iff its image edge lies on
`uniquePath` in `G`. -/
theorem IsBinaryTree.mem_edges_uniquePath_prune_iff {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂)
    {hT' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).IsTree}
    (a b : {v : V // v ≠ ι m₁ ∧ v ≠ ι m₂}) (e' : Sym2 {v : V // v ≠ ι m₁ ∧ v ≠ ι m₂}) :
    e'.map Subtype.val ∈ (hG.isTree.uniquePath a.1 b.1).edges ↔
      e' ∈ (hT'.uniquePath a b).edges := by
  have h := congrArg Walk.edges (hG.map_uniquePath_prune hm (hT' := hT') a b)
  rw [Walk.edges_map] at h
  have h' : (hT'.uniquePath a b).edges.map (Sym2.map Subtype.val) =
      (hG.isTree.uniquePath a.1 b.1).edges := h
  rw [← h']
  exact List.mem_map_of_injective (Sym2.map.injective Subtype.val_injective)

/-- For a boundary leaf `ι m` adjacent to `u`, the unique path to any `w ≠ ι m` starts with the
step `ι m → u`. -/
theorem IsBinaryTree.uniquePath_apply_of_adj [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {m : M} {u w : V} (hmu : G.Adj (ι m) u) (hw : w ≠ ι m) :
    hG.isTree.uniquePath (ι m) w = Walk.cons hmu (hG.isTree.uniquePath u w) := by
  classical
  let _ := Fintype.ofFinite V
  have hnot : ι m ∉ (hG.isTree.uniquePath u w).support :=
    notMem_support_of_isPath_of_degree_eq_one (hG.degree_eq_one_apply m)
      hmu.ne hw.symm (hG.isTree.uniquePath_isPath u w)
  exact (hG.isTree.uniquePath_eq_of_isPath ((hG.isTree.uniquePath_isPath u w).cons hnot)).symm

private lemma mem_edges_uniquePath_right_of_adj [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {m : M} {u w : V} (hmu : G.Adj (ι m) u) (hw : w ≠ ι m)
    {e : Sym2 V} (hne : e ≠ s(ι m, u)) :
    e ∈ (hG.isTree.uniquePath w (ι m)).edges ↔ e ∈ (hG.isTree.uniquePath w u).edges := by
  have hrev₁ : (hG.isTree.uniquePath w (ι m)).edges =
      ((hG.isTree.uniquePath (ι m) w).reverse).edges := by rw [hG.isTree.uniquePath_reverse]
  have hrev₂ : (hG.isTree.uniquePath u w).edges =
      ((hG.isTree.uniquePath w u).reverse).edges := by rw [hG.isTree.uniquePath_reverse]
  rw [hrev₁, Walk.edges_reverse, List.mem_reverse, hG.uniquePath_apply_of_adj hmu hw,
    Walk.edges_cons, List.mem_cons, hrev₂, Walk.edges_reverse, List.mem_reverse]
  simp [hne]

/-- For a moustache `(u, m₁, m₂)`, the unique path between `ι m₁` and `ι m₂` has length `2` and
passes through `u`. -/
theorem IsBinaryTree.uniquePath_moustache_endpoints [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) :
    hG.isTree.uniquePath (ι m₁) (ι m₂) =
      Walk.cons hm.adj_left (Walk.cons hm.adj_right.symm .nil) := by
  have hne : ι m₂ ≠ ι m₁ := fun h ↦ hm.ne (ι.injective h.symm)
  rw [hG.uniquePath_apply_of_adj hm.adj_left hne,
    ← hG.isTree.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hm.adj_right.symm)]

/-- Canonical embedding of the edge set of the pruned tree into `G.edgeSet`. -/
def IsMoustache.pruneEdgeMap {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (_hm : IsMoustache G ι u m₁ m₂) :
    (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet ↪ G.edgeSet where
  toFun e' := ⟨e'.1.map Subtype.val, by
    rcases e' with ⟨e', he'⟩; induction e' using Sym2.inductionOn with | _ a b => simpa using he'⟩
  inj' a b hab := Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab))

@[simp] theorem IsMoustache.val_pruneEdgeMap {G : SimpleGraph V} {ι : M ↪ V} {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet) :
    (hm.pruneEdgeMap e').1 = e'.1.map Subtype.val := rfl

private lemma pruneEdgeMap_ne_moustache_edge {G : SimpleGraph V} {ι : M ↪ V}
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂)
    (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet) :
    (hm.pruneEdgeMap e').1 ≠ s(ι m₁, u) ∧ (hm.pruneEdgeMap e').1 ≠ s(ι m₂, u) := by
  constructor <;> intro heq <;>
    [obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left (ι m₁) u);
     obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left (ι m₂) u)]
  · exact v.2.1 hv
  · exact v.2.2 hv

/-- Compatibility of `edgeCut` under moustache pruning on pairs of non-moustache boundary vertices.
-/
theorem IsBinaryTree.crosses_edgeCut_pruneEdgeMap_inl_inl [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet)
    (a b : {m : M // m ≠ m₁ ∧ m ≠ m₂}) :
    ((hG.prune_moustache hm).edgeCut e').Crosses (.inl a) (.inl b) ↔
      (hG.edgeCut (hm.pruneEdgeMap e')).Crosses a.1 b.1 := by
  rw [(hG.prune_moustache hm).crosses_edgeCut_iff_mem_edges_uniquePath,
    hG.crosses_edgeCut_iff_mem_edges_uniquePath]
  exact (hG.mem_edges_uniquePath_prune_iff hm _ _ e'.1).symm

/-- Compatibility of `edgeCut` under moustache pruning when the right boundary vertex is the new
leaf `Sum.inr ()` (compared with `m₁`). -/
theorem IsBinaryTree.crosses_edgeCut_pruneEdgeMap_inl_inr [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet)
    (a : {m : M // m ≠ m₁ ∧ m ≠ m₂}) :
    ((hG.prune_moustache hm).edgeCut e').Crosses (.inl a) (.inr ()) ↔
      (hG.edgeCut (hm.pruneEdgeMap e')).Crosses a.1 m₁ := by
  rw [(hG.prune_moustache hm).crosses_edgeCut_iff_mem_edges_uniquePath,
    hG.crosses_edgeCut_iff_mem_edges_uniquePath, ← hG.mem_edges_uniquePath_prune_iff hm _ _ e'.1]
  exact (mem_edges_uniquePath_right_of_adj hG hm.adj_left
    (fun h ↦ a.2.1 (ι.injective h)) (pruneEdgeMap_ne_moustache_edge hm e').1).symm

/-- Compatibility of `edgeCut` under moustache pruning when the right boundary vertex is the new
leaf `Sum.inr ()` (compared with `m₂`). -/
theorem IsBinaryTree.crosses_edgeCut_pruneEdgeMap_inl_inr_right [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet)
    (a : {m : M // m ≠ m₁ ∧ m ≠ m₂}) :
    ((hG.prune_moustache hm).edgeCut e').Crosses (.inl a) (.inr ()) ↔
      (hG.edgeCut (hm.pruneEdgeMap e')).Crosses a.1 m₂ := by
  rw [(hG.prune_moustache hm).crosses_edgeCut_iff_mem_edges_uniquePath,
    hG.crosses_edgeCut_iff_mem_edges_uniquePath, ← hG.mem_edges_uniquePath_prune_iff hm _ _ e'.1]
  exact (mem_edges_uniquePath_right_of_adj hG hm.adj_right
    (fun h ↦ a.2.2 (ι.injective h)) (pruneEdgeMap_ne_moustache_edge hm e').2).symm

/-- No edge of the pruned tree separates the two pruned moustache leaves `m₁` and `m₂`. -/
theorem IsBinaryTree.not_crosses_edgeCut_pruneEdgeMap_pair [Finite M] [Finite V]
    {G : SimpleGraph V} {ι : M ↪ V} (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M}
    (hm : IsMoustache G ι u m₁ m₂) (e' : (G.induce {v : V | v ≠ ι m₁ ∧ v ≠ ι m₂}).edgeSet) :
    ¬(hG.edgeCut (hm.pruneEdgeMap e')).Crosses m₁ m₂ := by
  rw [hG.crosses_edgeCut_iff_mem_edges_uniquePath, hG.uniquePath_moustache_endpoints hm]
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact (pruneEdgeMap_ne_moustache_edge hm e').1 h
  · exact (pruneEdgeMap_ne_moustache_edge hm e').2 (by rwa [Sym2.eq_swap])

/-- Characterization of the edges of `G` arising from the pruned tree. -/
theorem IsBinaryTree.mem_range_pruneEdgeMap_iff {G : SimpleGraph V} {ι : M ↪ V}
    {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) (e : G.edgeSet) :
    e ∈ Set.range hm.pruneEdgeMap ↔ ι m₁ ∉ e.1 ∧ ι m₂ ∉ e.1 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with | _ a b =>
    constructor
    · rintro ⟨e', he'⟩
      have hsub : e'.1.map Subtype.val = s(a, b) := by simpa using congrArg Subtype.val he'
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · change ι m₁ ∈ s(a, b) at h1; rw [← hsub] at h1
        obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp h1; exact v.2.1 hv
      · change ι m₂ ∈ s(a, b) at h2; rw [← hsub] at h2
        obtain ⟨v, -, hv⟩ := Sym2.mem_map.mp h2; exact v.2.2 hv
    · rintro ⟨h1, h2⟩
      have ha : a ≠ ι m₁ ∧ a ≠ ι m₂ :=
        ⟨fun h ↦ h1 (h ▸ Sym2.mem_mk_left _ _), fun h ↦ h2 (h ▸ Sym2.mem_mk_left _ _)⟩
      have hb : b ≠ ι m₁ ∧ b ≠ ι m₂ :=
        ⟨fun h ↦ h1 (h ▸ Sym2.mem_mk_right _ _), fun h ↦ h2 (h ▸ Sym2.mem_mk_right _ _)⟩
      refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), he⟩, Subtype.ext ?_⟩; simp

/-- Any edge of `G` outside the pruned tree is one of the two moustache edges `s(ι m₁, u)` or
`s(ι m₂, u)`. -/
theorem IsBinaryTree.notMem_range_pruneEdgeMap_iff [Finite V] {G : SimpleGraph V} {ι : M ↪ V}
    (hG : IsBinaryTree G ι) {u : V} {m₁ m₂ : M} (hm : IsMoustache G ι u m₁ m₂) (e : G.edgeSet) :
    e ∉ Set.range hm.pruneEdgeMap ↔ e.1 = s(ι m₁, u) ∨ e.1 = s(ι m₂, u) := by
  rw [IsBinaryTree.mem_range_pruneEdgeMap_iff hm e, not_and_or, not_not, not_not]
  obtain ⟨e₁, _, h1_uniq⟩ := hG.existsUnique_mem_edge m₁
  obtain ⟨e₂, _, h2_uniq⟩ := hG.existsUnique_mem_edge m₂
  have he1 : e₁ = ⟨s(ι m₁, u), hm.adj_left⟩ :=
    (h1_uniq ⟨s(ι m₁, u), hm.adj_left⟩ (Sym2.mem_mk_left _ _)).symm
  have he2 : e₂ = ⟨s(ι m₂, u), hm.adj_right⟩ :=
    (h2_uniq ⟨s(ι m₂, u), hm.adj_right⟩ (Sym2.mem_mk_left _ _)).symm
  subst he1 he2
  exact ⟨fun h ↦ h.imp (fun h1 ↦ congrArg Subtype.val (h1_uniq e h1))
      (fun h2 ↦ congrArg Subtype.val (h2_uniq e h2)),
    fun h ↦ by
      rcases h with h1 | h2
      · left; rw [h1]; exact Sym2.mem_mk_left _ _
      · right; rw [h2]; exact Sym2.mem_mk_left _ _⟩

end Moustaches

end Papers.arxiv_2607_27211
