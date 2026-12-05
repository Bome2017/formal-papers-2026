module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Ziad Ismaili Alaoui,
   Tamio-Vesa Nakajima, Shayan Shirazi Mofrad, Sebastian Wild, "Space-Efficient Hierholzer for
   Undirected Graphs", arXiv:2608.19081, https://arxiv.org/abs/2608.19081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.Graph.Tree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Space-Efficient Hierholzer on Undirected Multigraphs

This module defines the core mathematical and computational carriers for
*Space-Efficient Hierholzer for Undirected Graphs* (`arXiv:2608.19081`, Sections 1–2):

- `AdjArrayGraph n`: undirected multigraphs on `Fin n` represented by read-only, unsorted
  adjacency arrays without edge identifiers, allowing parallel edges and self-loops (loops appear
  once in `adj v` and count twice towards vertex degree).
- `AdjArrayGraph.toGraph`: canonical bridge to Mathlib/TauCeti/PaperLib's multigraph carrier
  `Graph (Fin n) (Sym2 (Fin n) × ℕ)`, preserving edge multiplicities, vertex degrees (with loops
  counted twice), edge count, evenness, and Eulerian circuits (`Graph.Walk.IsEulerianCircuit`).
- `IsValidWalk`, `edgeCount`, `IsEulerianTourStream`, `IsSkeleton`: oriented-edge walk streams,
  edge-multiplicity conservation, spanning skeletons, and canonical lifting to
  `Graph.Walk.IsEulerianTrail` / `Graph.Walk.IsEulerianCircuit`.
- `InputQuery`, `StepMachine`, `StepMachine.comp`, `StepMachine.loopUnit`, and prefix-free word
  encoding (`encodeList`, `encodeFinFun`): a strictly first-order, read-only-query,
  append-only-output Word-RAM execution model with canonical injective word serialization
  (`wordSize s := (encode s).length`).
-/

public section

open Set
open scoped Graph Sym2 BigOperators

namespace Papers.arxiv_2608_19081

/-! ### 1. List and Fin Counting Helpers -/

section ListHelpers

/-- The length of a list over `Fin n` equals the sum of element multiplicities across `Fin n`. -/
theorem list_length_eq_sum_count {n : ℕ} (l : List (Fin n)) :
    l.length = ∑ v : Fin n, l.count v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih]
    have h1 : (∑ v : Fin n, if a = v then (1 : ℕ) else 0) = 1 := by simp
    omega

/-- Counting occurrences of `x` in `l.map f` via a filter on `l`. -/
theorem list_count_map_eq_countP {α β : Type*} [DecidableEq β] (f : α → β) (l : List α) (b : β) :
    (l.map f).count b = l.countP (fun a ↦ decide (f a = b)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, beq_iff_eq, decide_eq_true_eq, ih]

/-- For a list `l : List (Fin n)` with no duplicates, its length is at most `n`. -/
theorem list_length_le_of_nodup_fin {n : ℕ} {l : List (Fin n)} (hnd : l.Nodup) :
    l.length ≤ n := by
  have hle : l.toFinset.card ≤ Fintype.card (Fin n) := Finset.card_le_univ l.toFinset
  rw [List.toFinset_card_of_nodup hnd, Fintype.card_fin] at hle
  exact hle

end ListHelpers

/-! ### 2. Read-Only Adjacency-Array Multigraphs and Canonical `Graph` Bridge -/

section AdjArrayGraph

/-- An undirected multigraph on vertices `Fin n` represented by read-only, unsorted adjacency
arrays without edge identifiers (`main.tex` Section 2, Computational Model). Every non-loop edge
`{u, v}` appears once as `v` in `adj u` and once as `u` in `adj v`; each self-loop at `u` appears
once as `u` in `adj u`. -/
@[ext]
structure AdjArrayGraph (n : ℕ) where
  /-- Read-only unsorted adjacency array of each vertex `v : Fin n`. -/
  adj : Fin n → Array (Fin n)
  /-- Symmetry of edge multiplicities across endpoints. -/
  symm : ∀ u v : Fin n, (adj u).toList.count v = (adj v).toList.count u

/-- The adjacency list underlying the read-only array `G.adj v`. -/
def AdjArrayGraph.row {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) : List (Fin n) :=
  (G.adj v).toList

/-- The multiplicity of undirected edges joining `u` and `v` in `G` (including self-loops when
`u = v`). -/
def AdjArrayGraph.mult {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) : ℕ :=
  (G.row u).count v

/-- Edge multiplicity is symmetric in its two endpoints. -/
theorem AdjArrayGraph.mult_symm {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) :
    G.mult u v = G.mult v u :=
  G.symm u v

/-- Edge multiplicity viewed as a function on unordered vertex pairs `Sym2 (Fin n)`. -/
def AdjArrayGraph.pairMult {n : ℕ} (G : AdjArrayGraph n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨G.mult, G.mult_symm⟩

/-- Evaluation of `G.pairMult` on `s(u, v)`. -/
@[simp]
theorem AdjArrayGraph.pairMult_mk {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) :
    G.pairMult s(u, v) = G.mult u v := by rfl

/-- The length of `G.row v` equals the sum of multiplicities incident to `v`. -/
theorem AdjArrayGraph.length_row_eq_sum_mult {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    (G.row v).length = ∑ u : Fin n, G.mult v u :=
  list_length_eq_sum_count (G.row v)

/-- Degree of vertex `v` in `G`, counting each non-loop edge once and each self-loop twice
(`main.tex` Section 2, Definitions). -/
def AdjArrayGraph.degree {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) : ℕ :=
  (G.row v).length + G.mult v v

/-- Degree of `v` equals `(∑ u, G.mult v u) + G.mult v v`. -/
theorem AdjArrayGraph.degree_eq_sum_mult_add_self {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    G.degree v = (∑ u : Fin n, G.mult v u) + G.mult v v := by
  rw [AdjArrayGraph.degree, G.length_row_eq_sum_mult v]

/-- Row length is bounded above by vertex degree. -/
theorem AdjArrayGraph.length_row_le_degree {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    (G.row v).length ≤ G.degree v :=
  Nat.le_add_right _ _

/-- Total number of undirected edges `m` in `G` (counting parallel copies and self-loops). -/
def AdjArrayGraph.numEdges {n : ℕ} (G : AdjArrayGraph n) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u ≤ v then G.mult u v else 0

/-- **Handshake Lemma for `AdjArrayGraph`**: `∑ v, G.degree v = 2 * G.numEdges`. -/
theorem AdjArrayGraph.sum_degree_eq_two_mul_numEdges {n : ℕ} (G : AdjArrayGraph n) :
    ∑ v : Fin n, G.degree v = 2 * G.numEdges := by
  have hpt : ∀ u v : Fin n,
      G.mult u v + (if u = v then G.mult u v else 0) =
        (if u ≤ v then G.mult u v else 0) + (if v ≤ u then G.mult u v else 0) := by
    intro u v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hne : u ≠ v := ne_of_lt hlt
      have hle : u ≤ v := le_of_lt hlt
      have hnle : ¬ v ≤ u := not_le_of_gt hlt
      simp only [hne, hle, hnle, ↓reduceIte, add_zero]
    · simp only [le_refl, ↓reduceIte]
    · have hne : u ≠ v := ne_of_gt hgt
      have hle : v ≤ u := le_of_lt hgt
      have hnle : ¬ u ≤ v := not_le_of_gt hgt
      simp only [hne, hle, hnle, ↓reduceIte, add_zero, zero_add]
  have hsum :
      (∑ u : Fin n, ∑ v : Fin n, (G.mult u v + if u = v then G.mult u v else 0)) =
        (∑ u : Fin n, ∑ v : Fin n,
          ((if u ≤ v then G.mult u v else 0) + if v ≤ u then G.mult u v else 0)) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hpt u v
  have hlhs :
      (∑ u : Fin n, ∑ v : Fin n, (G.mult u v + if u = v then G.mult u v else 0)) =
        ∑ u : Fin n, G.degree u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_add_distrib, G.degree_eq_sum_mult_add_self u]
    congr 1
    simp
  have hrhs :
      (∑ u : Fin n, ∑ v : Fin n,
        ((if u ≤ v then G.mult u v else 0) + if v ≤ u then G.mult u v else 0)) =
        2 * G.numEdges := by
    simp only [Finset.sum_add_distrib]
    have hswap :
        (∑ u : Fin n, ∑ v : Fin n, if v ≤ u then G.mult u v else 0) = G.numEdges := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [G.mult_symm u v]
    rw [hswap, AdjArrayGraph.numEdges, two_mul]
  rw [← hlhs, hsum, hrhs]

/-- Sum of adjacency-array lengths is at most `2 * G.numEdges`. -/
theorem AdjArrayGraph.sum_length_row_le_two_mul_numEdges {n : ℕ} (G : AdjArrayGraph n) :
    ∑ v : Fin n, (G.row v).length ≤ 2 * G.numEdges := by
  calc
    ∑ v : Fin n, (G.row v).length ≤ ∑ v : Fin n, G.degree v :=
      Finset.sum_le_sum fun v _ ↦ G.length_row_le_degree v
    _ = 2 * G.numEdges := G.sum_degree_eq_two_mul_numEdges

/-- Total number of edges is at most the sum of adjacency-array lengths. -/
theorem AdjArrayGraph.numEdges_le_sum_length_row {n : ℕ} (G : AdjArrayGraph n) :
    G.numEdges ≤ ∑ v : Fin n, (G.row v).length := by
  rw [AdjArrayGraph.numEdges]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [G.length_row_eq_sum_mult u]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs <;> omega

/-- Every edge multiplicity is bounded above by `G.numEdges`. -/
theorem AdjArrayGraph.mult_le_numEdges {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) :
    G.mult u v ≤ G.numEdges := by
  by_cases huv : u ≤ v
  · have h1 : (if u ≤ v then G.mult u v else 0) ≤
        ∑ w : Fin n, if u ≤ w then G.mult u w else 0 :=
      Finset.single_le_sum (f := fun w ↦ if u ≤ w then G.mult u w else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have h2 : (∑ w : Fin n, if u ≤ w then G.mult u w else 0) ≤ G.numEdges :=
      Finset.single_le_sum (f := fun x ↦ ∑ w : Fin n, if x ≤ w then G.mult x w else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    simp only [huv, ↓reduceIte] at h1
    omega
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [G.mult_symm u v]
    have h1 : (if v ≤ u then G.mult v u else 0) ≤
        ∑ w : Fin n, if v ≤ w then G.mult v w else 0 :=
      Finset.single_le_sum (f := fun w ↦ if v ≤ w then G.mult v w else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    have h2 : (∑ w : Fin n, if v ≤ w then G.mult v w else 0) ≤ G.numEdges :=
      Finset.single_le_sum (f := fun x ↦ ∑ w : Fin n, if x ≤ w then G.mult x w else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    simp only [hvu, ↓reduceIte] at h1
    omega

/-- In an even multigraph without isolated vertices, every vertex has degree at least `2`, so
`n ≤ G.numEdges`. -/
theorem AdjArrayGraph.le_numEdges_of_even_noIsolated {n : ℕ} (G : AdjArrayGraph n)
    (heven : ∀ v : Fin n, Even (G.degree v)) (hnoiso : ∀ v : Fin n, 0 < G.degree v) :
    n ≤ G.numEdges := by
  have h2 : ∀ v : Fin n, 2 ≤ G.degree v := fun v ↦ by
    obtain ⟨k, hk⟩ := heven v
    have hpos := hnoiso v
    omega
  have hsum : 2 * n ≤ ∑ v : Fin n, G.degree v := by
    calc
      2 * n = ∑ _v : Fin n, 2 := by simp [mul_comm]
      _ ≤ ∑ v : Fin n, G.degree v := Finset.sum_le_sum fun v _ ↦ h2 v
  rw [G.sum_degree_eq_two_mul_numEdges] at hsum
  omega

/-- The canonical Mathlib/TauCeti/PaperLib multigraph `Graph (Fin n) (Sym2 (Fin n) × ℕ)`
associated to `G : AdjArrayGraph n`, with parallel edges and self-loops indexed by
`(s(x, y), k)` for `k < G.mult x y`. -/
@[expose]
def AdjArrayGraph.toGraph {n : ℕ} (G : AdjArrayGraph n) : Graph (Fin n) (Sym2 (Fin n) × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | e.2 < G.pairMult e.1}
  IsLink e x y := e.1 = s(x, y) ∧ e.2 < G.mult x y
  isLink_symm _ _ := ⟨fun _ _ h ↦
    ⟨by rw [h.1, Sym2.eq_swap], by rw [G.mult_symm]; exact h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ a b c d h₁ h₂ := by
    have heq : s(a, b) = s(c, d) := h₁.1.symm.trans h₂.1
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    rcases e with ⟨p, k⟩
    induction p using Sym2.ind with
    | _ x y =>
      constructor
      · intro hk
        exact ⟨x, y, rfl, hk⟩
      · rintro ⟨u, v, hp, hk⟩
        dsimp only at hp hk ⊢
        simp only [Set.mem_ofPred_eq, hp, AdjArrayGraph.pairMult_mk]
        exact hk
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- The vertex set of `G.toGraph` is `Set.univ`. -/
@[simp]
theorem AdjArrayGraph.vertexSet_toGraph {n : ℕ} (G : AdjArrayGraph n) :
    V(G.toGraph) = Set.univ := rfl

/-- Link characterization of `G.toGraph`. -/
@[simp]
theorem AdjArrayGraph.isLink_toGraph {n : ℕ} (G : AdjArrayGraph n)
    (e : Sym2 (Fin n) × ℕ) (x y : Fin n) :
    G.toGraph.IsLink e x y ↔ e.1 = s(x, y) ∧ e.2 < G.mult x y := Iff.rfl

/-- Edge-set membership characterization of `G.toGraph`. -/
@[simp]
theorem AdjArrayGraph.mem_edgeSet_toGraph {n : ℕ} (G : AdjArrayGraph n)
    (e : Sym2 (Fin n) × ℕ) :
    e ∈ E(G.toGraph) ↔ e.2 < G.pairMult e.1 := Iff.rfl

/-- `G.toGraph` has finitely many edges. -/
theorem AdjArrayGraph.finite_edgeSet_toGraph {n : ℕ} (G : AdjArrayGraph n) :
    E(G.toGraph).Finite := by
  have hsub : E(G.toGraph) ⊆ ⋃ p : Sym2 (Fin n), (fun k ↦ (p, k)) '' Set.Iio (G.pairMult p) := by
    intro ⟨p, k⟩ hk
    exact mem_iUnion.mpr ⟨p, ⟨k, hk, rfl⟩⟩
  exact (Set.finite_iUnion fun p ↦ (Set.finite_Iio (G.pairMult p)).image _).subset hsub

/-- The link edge set between `x` and `y` in `G.toGraph` has cardinality `G.mult x y`. -/
theorem AdjArrayGraph.edgeMultiplicity_toGraph {n : ℕ} (G : AdjArrayGraph n) (x y : Fin n) :
    G.toGraph.edgeMultiplicity x y = G.mult x y := by
  have hlink : G.toGraph.linkEdgeSet x y =
      (fun k ↦ (s(x, y), k)) '' (Finset.range (G.mult x y) : Set ℕ) := by
    ext ⟨p, k⟩
    simp only [Graph.mem_linkEdgeSet_iff, isLink_toGraph, mem_image, Finset.mem_coe,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, hk⟩; exact ⟨k, hk, rfl, rfl⟩
    · rintro ⟨k', hk', rfl, rfl⟩; exact ⟨rfl, hk'⟩
  rw [Graph.edgeMultiplicity_def, hlink,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Set.ncard_coe_finset, Finset.card_range]

private theorem ncard_biUnion_finset_local {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

/-- Vertex degree in `G.toGraph` agrees exactly with `G.degree`, counting loops twice. -/
theorem AdjArrayGraph.degree_toGraph {n : ℕ} (G : AdjArrayGraph n) (x : Fin n) :
    G.toGraph.degree x = G.degree x := by
  have hEfin : E(G.toGraph).Finite := G.finite_edgeSet_toGraph
  have hincFin : (G.toGraph.incidenceSet x).Finite :=
    hEfin.subset (G.toGraph.incidenceSet_subset_edgeSet x)
  have hinc : G.toGraph.incidenceSet x =
      ⋃ y ∈ (Finset.univ : Finset (Fin n)), G.toGraph.linkEdgeSet x y := by
    ext e
    simp only [Graph.mem_incidenceSet, Graph.Inc, mem_iUnion, Finset.mem_univ, exists_prop,
      true_and, Graph.mem_linkEdgeSet_iff]
  have hincCard : (G.toGraph.incidenceSet x).ncard = ∑ y : Fin n, G.mult x y := by
    rw [hinc, ncard_biUnion_finset_local]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Graph.edgeMultiplicity_def, G.edgeMultiplicity_toGraph x y]
    · intro y₁ _ y₂ _ hne
      exact G.toGraph.disjoint_linkEdgeSet_of_ne_right x hne
    · intro y _
      exact Graph.finite_linkEdgeSet hEfin x y
  have hloop : G.toGraph.loopSet x = G.toGraph.linkEdgeSet x x := by
    ext e
    simp only [Graph.mem_loopSet, Graph.mem_linkEdgeSet_iff, Graph.isLink_self_iff]
  have hloopCard : (G.toGraph.loopSet x).ncard = G.mult x x := by
    rw [hloop, ← Graph.edgeMultiplicity_def, G.edgeMultiplicity_toGraph x x]
  rw [G.toGraph.degree_eq_ncard_add_ncard hincFin, hincCard, hloopCard,
    G.degree_eq_sum_mult_add_self x]

/-- The edge count of `G.toGraph` equals `G.numEdges`. -/
theorem AdjArrayGraph.ncard_edgeSet_toGraph {n : ℕ} (G : AdjArrayGraph n) :
    E(G.toGraph).ncard = G.numEdges := by
  classical
  have _ : Finite V(G.toGraph) := Set.toFinite _
  have _ : Fintype V(G.toGraph) := Fintype.ofFinite _
  have _ : Finite E(G.toGraph) := G.finite_edgeSet_toGraph.to_subtype
  have h1 : ∑ x : V(G.toGraph), G.toGraph.degree x.1 = 2 * E(G.toGraph).ncard :=
    G.toGraph.sum_degree_eq_two_mul_ncard_edgeSet
  have h2 : ∑ x : V(G.toGraph), G.toGraph.degree x.1 = ∑ x : Fin n, G.degree x := by
    refine Finset.sum_bij (fun (x : V(G.toGraph)) _ ↦ x.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x _ ↦ ⟨⟨x, trivial⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ ↦ G.degree_toGraph x.1)
  rw [h2, G.sum_degree_eq_two_mul_numEdges] at h1
  omega

/-- `G.toGraph` is even if and only if every vertex of `G` has even `G.degree`. -/
theorem AdjArrayGraph.isEven_toGraph_iff {n : ℕ} (G : AdjArrayGraph n) :
    G.toGraph.IsEven ↔ ∀ v : Fin n, Even (G.degree v) := by
  have _ : Finite E(G.toGraph) := G.finite_edgeSet_toGraph.to_subtype
  rw [G.toGraph.isEven_iff_forall_even_degree]
  constructor
  · intro h v; rw [← G.degree_toGraph v]; exact h v trivial
  · intro h v _; rw [G.degree_toGraph v]; exact h v

/-- `G` has no isolated vertices if and only if every vertex has positive degree in `G`. -/
def AdjArrayGraph.NoIsolated {n : ℕ} (G : AdjArrayGraph n) : Prop :=
  ∀ v : Fin n, 0 < G.degree v

/-- Standing assumption of `main.tex`: `G` is a connected, even undirected multigraph on
`n ≥ 2` vertices with no isolated vertices (equivalently, Eulerian with `n ≥ 2` and no isolated
vertices). -/
def AdjArrayGraph.IsEulerianMultigraph {n : ℕ} (G : AdjArrayGraph n) : Prop :=
  2 ≤ n ∧ G.NoIsolated ∧ G.toGraph.Connected ∧ G.toGraph.IsEven

/-- Under `2 ≤ n` and `G.NoIsolated`, `G.toGraph.HasEulerianCircuit` holds iff `G.toGraph` is
connected and even. -/
theorem AdjArrayGraph.isEulerianMultigraph_iff_hasEulerianCircuit {n : ℕ} (G : AdjArrayGraph n)
    (hn : 2 ≤ n) (hnoiso : G.NoIsolated) :
    G.IsEulerianMultigraph ↔ G.toGraph.HasEulerianCircuit := by
  have _ : Finite V(G.toGraph) := Set.toFinite _
  have _ : Finite E(G.toGraph) := G.finite_edgeSet_toGraph.to_subtype
  have hact_univ : G.toGraph.activeVertexSet = Set.univ := by
    ext v
    simp only [Graph.mem_activeVertexSet_iff, Set.mem_univ, iff_true]
    have hdeg : 0 < G.toGraph.degree v := by rw [G.degree_toGraph]; exact hnoiso v
    have hfin : (G.toGraph.incidenceSet v).Finite :=
      G.finite_edgeSet_toGraph.subset (G.toGraph.incidenceSet_subset_edgeSet v)
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 := (G.toGraph.degree_eq_zero_iff hfin).mpr hemp
    omega
  rw [AdjArrayGraph.IsEulerianMultigraph, G.toGraph.hasEulerianCircuit_iff]
  constructor
  · rintro ⟨_, _, hconn, heven⟩
    exact ⟨⟨⟨0, by omega⟩, trivial⟩, hconn.isActiveConnected, heven⟩
  · rintro ⟨_, hact, heven⟩
    refine ⟨hn, hnoiso, ?_, heven⟩
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨⟨0, by omega⟩, trivial⟩, fun x y _ _ ↦ ?_⟩
    exact (Graph.isActiveConnected_def G.toGraph).mp hact (hact_univ ▸ Set.mem_univ x)
      (hact_univ ▸ Set.mem_univ y)

end AdjArrayGraph

/-! ### 3. Oriented Edge Walk Streams, Skeletons, and Canonical Walk Lifting -/

section WalkStreams

/-- `IsValidWalk l u v` states that the list of oriented edges `l : List (Fin n × Fin n)` forms
a valid walk starting at `u` and ending at `v`. -/
inductive IsValidWalk {n : ℕ} : List (Fin n × Fin n) → Fin n → Fin n → Prop where
  /-- The empty walk from `u` to `u`. -/
  | nil (u : Fin n) : IsValidWalk [] u u
  /-- Prepending an oriented step `(u, v)` to a valid walk from `v` to `w`. -/
  | cons {u v w : Fin n} {rest : List (Fin n × Fin n)} :
      IsValidWalk rest v w → IsValidWalk ((u, v) :: rest) u w

/-- Concatenation of two compatible valid walks is a valid walk. -/
theorem IsValidWalk.append {n : ℕ} {l₁ l₂ : List (Fin n × Fin n)} {u v w : Fin n}
    (h₁ : IsValidWalk l₁ u v) (h₂ : IsValidWalk l₂ v w) :
    IsValidWalk (l₁ ++ l₂) u w := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons _ ih => exact IsValidWalk.cons (ih h₂)

/-- Reversing an oriented edge list by swapping endpoints of each edge and reversing order. -/
@[expose]
def reverseWalk {n : ℕ} (l : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  (l.map fun e ↦ (e.2, e.1)).reverse

/-- Reversing a valid walk from `u` to `v` gives a valid walk from `v` to `u`. -/
theorem IsValidWalk.reverse {n : ℕ} {l : List (Fin n × Fin n)} {u v : Fin n}
    (h : IsValidWalk l u v) : IsValidWalk (reverseWalk l) v u := by
  induction h with
  | nil u => exact IsValidWalk.nil u
  | @cons u v w rest _ ih =>
    have hstep : reverseWalk ((u, v) :: rest) = reverseWalk rest ++ [(v, u)] := by
      simp [reverseWalk]
    rw [hstep]
    exact ih.append (IsValidWalk.cons (IsValidWalk.nil u))

/-- Undirected edge multiplicity of unordered pair `p : Sym2 (Fin n)` in an oriented edge list. -/
def pairEdgeCount {n : ℕ} (l : List (Fin n × Fin n)) (p : Sym2 (Fin n)) : ℕ :=
  (l.map fun e ↦ s(e.1, e.2)).count p

/-- Undirected edge multiplicity of `{x, y}` in an oriented edge list `l`. -/
def edgeCount {n : ℕ} (l : List (Fin n × Fin n)) (x y : Fin n) : ℕ :=
  pairEdgeCount l s(x, y)

/-- `edgeCount` is symmetric in `x` and `y`. -/
theorem edgeCount_symm {n : ℕ} (l : List (Fin n × Fin n)) (x y : Fin n) :
    edgeCount l x y = edgeCount l y x := by
  simp only [edgeCount, Sym2.eq_swap]

/-- Empty walk has zero count on every pair. -/
@[simp]
theorem pairEdgeCount_nil {n : ℕ} (p : Sym2 (Fin n)) :
    pairEdgeCount ([] : List (Fin n × Fin n)) p = 0 := by rfl

/-- Empty walk has zero `edgeCount`. -/
@[simp]
theorem edgeCount_nil {n : ℕ} (x y : Fin n) : edgeCount ([] : List (Fin n × Fin n)) x y = 0 := by
  rfl

/-- `pairEdgeCount` on a cons step. -/
@[simp]
theorem pairEdgeCount_cons {n : ℕ} (e : Fin n × Fin n) (l : List (Fin n × Fin n))
    (p : Sym2 (Fin n)) :
    pairEdgeCount (e :: l) p = pairEdgeCount l p + if s(e.1, e.2) = p then 1 else 0 := by
  simp only [pairEdgeCount, List.map_cons, List.count_cons, beq_iff_eq]

/-- `pairEdgeCount` is additive under list concatenation. -/
@[simp]
theorem pairEdgeCount_append {n : ℕ} (l₁ l₂ : List (Fin n × Fin n)) (p : Sym2 (Fin n)) :
    pairEdgeCount (l₁ ++ l₂) p = pairEdgeCount l₁ p + pairEdgeCount l₂ p := by
  simp only [pairEdgeCount, List.map_append, List.count_append]

/-- `edgeCount` is additive under list concatenation. -/
@[simp]
theorem edgeCount_append {n : ℕ} (l₁ l₂ : List (Fin n × Fin n)) (x y : Fin n) :
    edgeCount (l₁ ++ l₂) x y = edgeCount l₁ x y + edgeCount l₂ x y :=
  pairEdgeCount_append l₁ l₂ s(x, y)

/-- Reversing an oriented edge list preserves `pairEdgeCount`. -/
@[simp]
theorem pairEdgeCount_reverseWalk {n : ℕ} (l : List (Fin n × Fin n)) (p : Sym2 (Fin n)) :
    pairEdgeCount (reverseWalk l) p = pairEdgeCount l p := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    have hstep : reverseWalk (e :: t) = reverseWalk t ++ [(e.2, e.1)] := by
      simp [reverseWalk]
    rw [hstep, pairEdgeCount_append, ih, pairEdgeCount_cons, pairEdgeCount_cons,
      pairEdgeCount_nil, zero_add, Sym2.eq_swap]

/-- Vertex sequence visited by a walk starting at `u`. -/
def walkVertices {n : ℕ} (u : Fin n) : List (Fin n × Fin n) → List (Fin n)
  | [] => [u]
  | (_, v) :: rest => u :: walkVertices v rest

/-- A stream `tour : List (Fin n × Fin n)` is an Eulerian tour of `G` if it is a valid closed
walk traversing every undirected edge of `G` with exact multiplicity `G.mult x y`. -/
def IsEulerianTourStream {n : ℕ} (G : AdjArrayGraph n) (tour : List (Fin n × Fin n)) : Prop :=
  ∃ u : Fin n, IsValidWalk tour u u ∧ ∀ x y : Fin n, edgeCount tour x y = G.mult x y

/-- A stream `trail : List (Fin n × Fin n)` is an open Eulerian walk from `s` to `t` in `G`. -/
def IsEulerianWalkStream {n : ℕ} (G : AdjArrayGraph n) (s t : Fin n)
    (trail : List (Fin n × Fin n)) : Prop :=
  IsValidWalk trail s t ∧ ∀ x y : Fin n, edgeCount trail x y = G.mult x y

/-- A *skeleton* of `G` (`main.tex` Section 2) is a spanning closed edge-simple walk containing
at most `2 * n` edges. -/
def IsSkeleton {n : ℕ} (G : AdjArrayGraph n) (S : List (Fin n × Fin n)) : Prop :=
  ∃ u : Fin n,
    IsValidWalk S u u ∧
    (∀ x y : Fin n, edgeCount S x y ≤ G.mult x y) ∧
    (∀ v : Fin n, v ∈ walkVertices u S) ∧
    S.length ≤ 2 * n

private def liftWalkAux {n : ℕ} (G : AdjArrayGraph n) :
    (pref rest : List (Fin n × Fin n)) → {u v : Fin n} →
    IsValidWalk rest u v →
    (∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ rest) p ≤ G.pairMult p) →
    G.toGraph.Walk u v
  | _, [], u, v, hw, _ =>
    have huv : u = v := by cases hw; rfl
    huv ▸ .nil
  | pref, (a, b) :: rest, u, v, hw, hle =>
    have hua : u = a := by cases hw; rfl
    have hrest : IsValidWalk rest b v := by cases hw with | cons h => exact h
    let k := pairEdgeCount pref s(a, b)
    have hk : k < G.mult a b := by
      have h := hle s(a, b)
      rw [pairEdgeCount_append, pairEdgeCount_cons, AdjArrayGraph.pairMult_mk] at h
      simp only [↓reduceIte] at h
      omega
    have hlink : G.toGraph.IsLink (s(a, b), k) a b := ⟨rfl, hk⟩
    have hle' : ∀ p : Sym2 (Fin n),
        pairEdgeCount ((pref ++ [(a, b)]) ++ rest) p ≤ G.pairMult p := by
      intro p
      rw [List.append_assoc]
      exact hle p
    hua.symm ▸ .cons (s(a, b), k) hlink (liftWalkAux G (pref ++ [(a, b)]) rest hrest hle')

private theorem liftWalkAux_nil {n : ℕ} (G : AdjArrayGraph n) (pref : List (Fin n × Fin n))
    (u : Fin n) (hle : ∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ []) p ≤ G.pairMult p) :
    liftWalkAux G pref [] (.nil u) hle = .nil := rfl

private theorem liftWalkAux_cons {n : ℕ} (G : AdjArrayGraph n)
    (pref rest : List (Fin n × Fin n)) {a b w : Fin n} (hrest : IsValidWalk rest b w)
    (hle : ∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ (a, b) :: rest) p ≤ G.pairMult p) :
    ∃ (hlink : G.toGraph.IsLink (s(a, b), pairEdgeCount pref s(a, b)) a b)
      (hle' : ∀ p : Sym2 (Fin n),
        pairEdgeCount ((pref ++ [(a, b)]) ++ rest) p ≤ G.pairMult p),
      liftWalkAux G pref ((a, b) :: rest) (.cons hrest) hle =
        Graph.Walk.cons (s(a, b), pairEdgeCount pref s(a, b)) hlink
          (liftWalkAux G (pref ++ [(a, b)]) rest hrest hle') := by
  refine ⟨⟨rfl, ?_⟩, fun p ↦ by rw [List.append_assoc]; exact hle p, rfl⟩
  have h := hle s(a, b)
  rw [pairEdgeCount_append, pairEdgeCount_cons, AdjArrayGraph.pairMult_mk] at h
  simp only [↓reduceIte] at h
  omega

private theorem edges_liftWalkAux_mem_iff {n : ℕ} (G : AdjArrayGraph n)
    (pref rest : List (Fin n × Fin n)) {u v : Fin n} (hrest : IsValidWalk rest u v)
    (hle : ∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ rest) p ≤ G.pairMult p)
    (e : Sym2 (Fin n) × ℕ) :
    e ∈ (liftWalkAux G pref rest hrest hle).edges ↔
      pairEdgeCount pref e.1 ≤ e.2 ∧ e.2 < pairEdgeCount pref e.1 + pairEdgeCount rest e.1 := by
  induction hrest generalizing pref with
  | nil u =>
    rw [liftWalkAux_nil]
    simp only [Graph.Walk.edges_nil, List.not_mem_nil, pairEdgeCount_nil, add_zero,
      false_iff, not_and, not_lt]
    intro h; exact h
  | @cons a b w rest hrest ih =>
    obtain ⟨_, hle', hEq⟩ := liftWalkAux_cons G pref rest hrest hle
    rw [hEq]
    simp only [Graph.Walk.edges_cons, List.mem_cons]
    rw [ih (pref ++ [(a, b)]) hle']
    have hp : pairEdgeCount (pref ++ [(a, b)]) e.1 =
        pairEdgeCount pref e.1 + if s(a, b) = e.1 then 1 else 0 := by
      rw [pairEdgeCount_append, pairEdgeCount_cons, pairEdgeCount_nil, zero_add]
    rw [hp, pairEdgeCount_cons]
    by_cases hpe : s(a, b) = e.1
    · simp only [hpe, ↓reduceIte]
      constructor
      · rintro (he | ⟨h1, h2⟩)
        · rw [he]; dsimp only; exact ⟨le_refl _, by omega⟩
        · omega
      · rintro ⟨h1, h2⟩
        by_cases heq : e.2 = pairEdgeCount pref e.1
        · left; rcases e with ⟨p, r⟩; dsimp only at hpe heq ⊢
          rw [← hpe] at heq ⊢; exact Prod.ext rfl heq
        · right; omega
    · simp only [hpe, ↓reduceIte, add_zero]
      constructor
      · rintro (he | h)
        · exact absurd (congrArg Prod.fst he).symm hpe
        · exact h
      · intro h; exact Or.inr h

private theorem nodup_edges_liftWalkAux {n : ℕ} (G : AdjArrayGraph n)
    (pref rest : List (Fin n × Fin n)) {u v : Fin n} (hrest : IsValidWalk rest u v)
    (hle : ∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ rest) p ≤ G.pairMult p) :
    (liftWalkAux G pref rest hrest hle).edges.Nodup := by
  induction hrest generalizing pref with
  | nil _ => rw [liftWalkAux_nil]; simp
  | @cons a b w rest hrest ih =>
    obtain ⟨_, hle', hEq⟩ := liftWalkAux_cons G pref rest hrest hle
    rw [hEq]
    simp only [Graph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, ih (pref ++ [(a, b)]) hle'⟩
    rw [edges_liftWalkAux_mem_iff]
    have hp : pairEdgeCount (pref ++ [(a, b)]) s(a, b) = pairEdgeCount pref s(a, b) + 1 := by
      rw [pairEdgeCount_append, pairEdgeCount_cons, pairEdgeCount_nil, zero_add]
      simp only [↓reduceIte]
    rw [hp]
    omega

private theorem length_liftWalkAux {n : ℕ} (G : AdjArrayGraph n)
    (pref rest : List (Fin n × Fin n)) {u v : Fin n} (hrest : IsValidWalk rest u v)
    (hle : ∀ p : Sym2 (Fin n), pairEdgeCount (pref ++ rest) p ≤ G.pairMult p) :
    (liftWalkAux G pref rest hrest hle).length = rest.length := by
  induction hrest generalizing pref with
  | nil _ => rw [liftWalkAux_nil]; simp
  | @cons a b w rest hrest ih =>
    obtain ⟨_, hle', hEq⟩ := liftWalkAux_cons G pref rest hrest hle
    rw [hEq]
    simp only [Graph.Walk.length_cons, List.length_cons]
    exact congrArg Nat.succ (ih (pref ++ [(a, b)]) hle')

/-- **Canonical Walk Lifting Theorem (Open/Closed Eulerian Trails)**: any valid walk stream
`trail : List (Fin n × Fin n)` from `s` to `t` with exact edge multiplicities `G.mult` lifts to a
canonical `PaperLib` Eulerian trail `p : G.toGraph.Walk s t` of length `trail.length`. -/
theorem IsEulerianWalkStream.exists_toGraph_walk {n : ℕ} {G : AdjArrayGraph n} {s t : Fin n}
    {trail : List (Fin n × Fin n)} (h : IsEulerianWalkStream G s t trail) :
    ∃ p : G.toGraph.Walk s t, p.IsEulerianTrail ∧ p.length = trail.length := by
  have hcnt : ∀ p : Sym2 (Fin n), pairEdgeCount trail p = G.pairMult p := by
    intro p
    induction p using Sym2.ind with
    | _ x y => exact h.2 x y
  have hle : ∀ p : Sym2 (Fin n), pairEdgeCount ([] ++ trail) p ≤ G.pairMult p := by
    intro p; simp only [List.nil_append, hcnt p, le_refl]
  let p := liftWalkAux G [] trail h.1 hle
  refine ⟨p, ?_, length_liftWalkAux G [] trail h.1 hle⟩
  rw [Graph.Walk.isEulerianTrail_def]
  refine ⟨(Graph.Walk.isTrail_def p).mpr (nodup_edges_liftWalkAux G [] trail h.1 hle), ?_⟩
  intro e he
  rw [edges_liftWalkAux_mem_iff]
  rw [AdjArrayGraph.mem_edgeSet_toGraph] at he
  simp only [pairEdgeCount_nil, Nat.zero_le, zero_add, true_and, hcnt e.1]
  exact he

/-- **Canonical Eulerian Circuit Lifting Theorem**: any Eulerian tour stream `tour` of `G` lifts
to a canonical `PaperLib` Eulerian circuit `p : G.toGraph.Walk u u` (`p.IsEulerianCircuit`). -/
theorem IsEulerianTourStream.exists_toGraph_circuit {n : ℕ} {G : AdjArrayGraph n}
    {tour : List (Fin n × Fin n)} (h : IsEulerianTourStream G tour) :
    ∃ (u : Fin n) (p : G.toGraph.Walk u u), p.IsEulerianCircuit ∧ p.length = tour.length := by
  obtain ⟨u, hw, hcnt⟩ := h
  obtain ⟨p, hp, hlen⟩ := IsEulerianWalkStream.exists_toGraph_walk (G := G) (s := u) (t := u)
    ⟨hw, hcnt⟩
  exact ⟨u, p, (Graph.Walk.isEulerianCircuit_def p).mpr ⟨trivial, hp⟩, hlen⟩

end WalkStreams

/-! ### 4. Prefix-Free Word Serialization and Read-Only / Append-Only Word-RAM Model -/

section WordRAM

/-- Prefix-free encoding of a list of words: length word followed by elements. -/
def encodeList (l : List ℕ) : List ℕ :=
  l.length :: l

/-- Length of `encodeList l` is `l.length + 1`. -/
@[simp]
theorem length_encodeList (l : List ℕ) : (encodeList l).length = l.length + 1 := by rfl

/-- `encodeList` is prefix-free: equal concatenations force equal encoded lists and tails. -/
theorem encodeList_append_inj {l₁ l₂ r₁ r₂ : List ℕ}
    (h : encodeList l₁ ++ r₁ = encodeList l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  simp only [encodeList, List.cons_append, List.cons.injEq] at h
  exact List.append_inj h.2 h.1

/-- Encoding of a fixed-size word array `Fin k → ℕ` as `k` words via `List.ofFn`. -/
def encodeFinFun {k : ℕ} (f : Fin k → ℕ) : List ℕ :=
  List.ofFn f

/-- Length of `encodeFinFun f` is `k`. -/
@[simp]
theorem length_encodeFinFun {k : ℕ} (f : Fin k → ℕ) : (encodeFinFun f).length = k :=
  List.length_ofFn

/-- `encodeFinFun` is prefix-free for fixed length `k`. -/
theorem encodeFinFun_append_inj {k : ℕ} {f₁ f₂ : Fin k → ℕ} {r₁ r₂ : List ℕ}
    (h : encodeFinFun f₁ ++ r₁ = encodeFinFun f₂ ++ r₂) : f₁ = f₂ ∧ r₁ = r₂ := by
  have hlen : (encodeFinFun f₁).length = (encodeFinFun f₂).length := by simp
  obtain ⟨hf, hr⟩ := List.append_inj h hlen
  exact ⟨List.ofFn_injective hf, hr⟩

/-- Encoding of a Boolean as a single word (`0` or `1`). -/
def encodeBool (b : Bool) : ℕ := if b then 1 else 0

/-- `encodeBool` is injective. -/
theorem encodeBool_injective : Function.Injective encodeBool := by
  intro a b h
  cases a <;> cases b <;> simp [encodeBool] at h ⊢

/-- Encoding of `Option (Fin n)` as a single word (`0` for `none`, `v.val + 1` for `some v`). -/
def encodeOptFin {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some v => v.val + 1

/-- `encodeOptFin` is injective. -/
theorem encodeOptFin_injective {n : ℕ} : Function.Injective (@encodeOptFin n) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [encodeOptFin, Nat.zero_ne_add_one, Nat.add_one_ne_zero,
      Nat.add_right_cancel_iff] at h
  · rfl
  · exact congrArg some (Fin.ext h)

/-- Encoding a list of oriented edges `List (Fin n × Fin n)` into `2 * l.length` words. -/
def encodeEdgeList {n : ℕ} (l : List (Fin n × Fin n)) : List ℕ :=
  l.flatMap fun e ↦ [e.1.val, e.2.val]

/-- Length of `encodeEdgeList l` is `2 * l.length`. -/
@[simp]
theorem length_encodeEdgeList {n : ℕ} (l : List (Fin n × Fin n)) :
    (encodeEdgeList l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    simp only [encodeEdgeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `encodeEdgeList` is injective. -/
theorem encodeEdgeList_injective {n : ℕ} : Function.Injective (@encodeEdgeList n) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encodeEdgeList] at h
  | cons e₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeEdgeList] at h
    | cons e₂ t₂ =>
      simp only [encodeEdgeList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have he : e₁ = e₂ := Prod.ext (Fin.ext h.1) (Fin.ext h.2.1)
      exact congrArg₂ List.cons he (ih h.2.2)

/-- Encoding a list of weighted virtual edges `List (Fin n × Fin n × ℕ)` into `3 * l.length`
words. -/
def encodeWeightedEdgeList {n : ℕ} (l : List (Fin n × Fin n × ℕ)) : List ℕ :=
  l.flatMap fun e ↦ [e.1.val, e.2.1.val, e.2.2]

/-- Length of `encodeWeightedEdgeList l` is `3 * l.length`. -/
@[simp]
theorem length_encodeWeightedEdgeList {n : ℕ} (l : List (Fin n × Fin n × ℕ)) :
    (encodeWeightedEdgeList l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    simp only [encodeWeightedEdgeList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `encodeWeightedEdgeList` is injective. -/
theorem encodeWeightedEdgeList_injective {n : ℕ} :
    Function.Injective (@encodeWeightedEdgeList n) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encodeWeightedEdgeList] at h
  | cons e₁ t₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encodeWeightedEdgeList] at h
    | cons e₂ t₂ =>
      simp only [encodeWeightedEdgeList, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      have he : e₁ = e₂ := Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) h.2.2.1)
      exact congrArg₂ List.cons he (ih h.2.2.2)

/-- A single constant-time read-only query to the input adjacency arrays `A(0), ..., A(n - 1)`. -/
inductive InputQuery (n : ℕ) where
  /-- No input query on this step (pure working-memory or output step). -/
  | none : InputQuery n
  /-- Read the length `|A(v)|` of vertex `v`'s adjacency array. -/
  | adjLen (v : Fin n) : InputQuery n
  /-- Read entry `A(v)[idx]` of vertex `v`'s adjacency array (returns `0` if `idx ≥ |A(v)|`). -/
  | adjEntry (v : Fin n) (idx : ℕ) : InputQuery n

/-- Constant-time read-only response of `G : AdjArrayGraph n` to an `InputQuery n`. -/
def AdjArrayGraph.answer {n : ℕ} (G : AdjArrayGraph n) : InputQuery n → ℕ
  | .none => 0
  | .adjLen v => (G.row v).length
  | .adjEntry v idx => ((G.row v)[idx]?).map Fin.val |>.getD 0

/-- Evaluation of `G.answer .none`. -/
@[simp]
theorem AdjArrayGraph.answer_none {n : ℕ} (G : AdjArrayGraph n) : G.answer .none = 0 := by rfl

/-- Evaluation of `G.answer (.adjLen v)`. -/
@[simp]
theorem AdjArrayGraph.answer_adjLen {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    G.answer (.adjLen v) = (G.row v).length := by rfl

/-- Evaluation of `G.answer (.adjEntry v idx)` for an in-bounds index `idx < (G.row v).length`. -/
theorem AdjArrayGraph.answer_adjEntry_of_lt {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) {idx : ℕ}
    (hidx : idx < (G.row v).length) :
    G.answer (.adjEntry v idx) = ((G.row v)[idx]'hidx).val := by
  simp only [AdjArrayGraph.answer, List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]

/-- A deterministic, strictly first-order Word-RAM machine with:
- read-only single-word query access (`query`) to the input adjacency arrays `G`,
- an append-only output stream (`Option (Fin n × Fin n)` emitted per step, never readable by
  `transition`), and
- canonically measured working memory (`wordSize s := (encode s).length`, certified by
  `encode_injective` so zero state can be hidden outside the accounted word budget). -/
structure StepMachine (n : ℕ) (In Out : Type) where
  /-- Working-memory state type. -/
  State : Type
  /-- Explicit injective serialization of working memory into a list of machine words. -/
  encode : State → List ℕ
  /-- Injectivity ensures `wordSize s := (encode s).length` accounts for all state information. -/
  encode_injective : Function.Injective encode
  /-- Initial working-memory state given phase input `x : In`. -/
  init : In → State
  /-- Halting predicate on working-memory states. -/
  isHalted : State → Bool
  /-- Single read-only query issued to the input adjacency arrays in state `s`. -/
  query : State → InputQuery n
  /-- Single-step state transition receiving ONLY `(s, G.answer (query s))` and optionally
  appending one oriented edge to the write-only output stream. -/
  transition : State → ℕ → State × Option (Fin n × Fin n)
  /-- Value extracted from a halted working-memory state (for sequential phase composition). -/
  result : State → Out

/-- Working memory consumption (in machine words) of state `s` of `M`. -/
@[expose]
def StepMachine.wordSize {n : ℕ} {In Out : Type} (M : StepMachine n In Out) (s : M.State) : ℕ :=
  (M.encode s).length

/-- Single step of `M` on read-only input `G`, advancing halted states idempotently with no
output. -/
def StepMachine.stepOnce {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (s : M.State) : M.State × Option (Fin n × Fin n) :=
  if M.isHalted s then (s, none) else M.transition s (G.answer (M.query s))

/-- Run `M` on read-only input `G` for `k` steps starting from state `s`, returning the final
state and the append-only output stream emitted during those `k` steps. -/
@[expose]
def StepMachine.run {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) : ℕ → M.State → M.State × List (Fin n × Fin n)
  | 0, s => (s, [])
  | k + 1, s =>
    if M.isHalted s then (s, [])
    else
      let (s', eOpt) := M.transition s (G.answer (M.query s))
      let (sf, rest) := M.run G k s'
      match eOpt with
      | none => (sf, rest)
      | some e => (sf, e :: rest)

/-- Running for `0` steps returns `(s, [])`. -/
@[simp]
theorem StepMachine.run_zero {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (s : M.State) :
    M.run G 0 s = (s, []) := by rfl

/-- Running from a halted state produces no further transitions or output. -/
theorem StepMachine.run_of_isHalted {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (k : ℕ) {s : M.State} (h : M.isHalted s = true) :
    M.run G k s = (s, []) := by
  cases k with
  | zero => rfl
  | succ k' => simp only [StepMachine.run, h, ↓reduceIte]

/-- Evaluation of `StepMachine.run` on `k + 1` steps when not halted. -/
theorem StepMachine.run_succ_of_not_halted {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (k : ℕ) {s : M.State} (h : M.isHalted s = false) :
    M.run G (k + 1) s =
      match M.transition s (G.answer (M.query s)) with
      | (s', none) => M.run G k s'
      | (s', some e) => ((M.run G k s').1, e :: (M.run G k s').2) := by
  simp only [StepMachine.run, h, Bool.false_eq_true, ↓reduceIte]
  rcases htr : M.transition s (G.answer (M.query s)) with ⟨s', _ | e⟩ <;> simp only [htr]

/-- Running for `k₁ + k₂` steps splits into running `k₁` steps followed by `k₂` steps,
concatenating the append-only output streams. -/
theorem StepMachine.run_add {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (k₁ k₂ : ℕ) (s : M.State) :
    M.run G (k₁ + k₂) s =
      ((M.run G k₂ (M.run G k₁ s).1).1,
        (M.run G k₁ s).2 ++ (M.run G k₂ (M.run G k₁ s).1).2) := by
  induction k₁ generalizing s with
  | zero => simp [StepMachine.run]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    by_cases hh : M.isHalted s = true
    · simp only [StepMachine.run, hh, ↓reduceIte, M.run_of_isHalted G k₂ hh, List.nil_append]
    · have hh' : M.isHalted s = false := Bool.eq_false_iff.mpr hh
      simp only [StepMachine.run, hh', Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (M.transition s (G.answer (M.query s))).1
      rw [hrec]
      cases (M.transition s (G.answer (M.query s))).2 <;> simp

/-- `M.ExecutesWithin G x T W sf out` records that starting from `M.init x`, machine `M` halts
in at most `T` steps at state `sf`, produces append-only output stream `out`, and uses at most
`W` words of working memory at every step `t ≤ T`. -/
def StepMachine.ExecutesWithin {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (x : In) (T W : ℕ) (sf : M.State)
    (out : List (Fin n × Fin n)) : Prop :=
  M.run G T (M.init x) = (sf, out) ∧
  M.isHalted sf = true ∧
  ∀ t ≤ T, M.wordSize (M.run G t (M.init x)).1 ≤ W

/-- Monotonicity of `ExecutesWithin` in the step budget `T` and space budget `W`. -/
theorem StepMachine.ExecutesWithin.mono {n : ℕ} {In Out : Type} {M : StepMachine n In Out}
    {G : AdjArrayGraph n} {x : In} {T T' W W' : ℕ} {sf : M.State}
    {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) (hT : T ≤ T') (hW : W ≤ W') :
    M.ExecutesWithin G x T' W' sf out := by
  obtain ⟨hrun, hhalt, hspace⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  refine ⟨?_, hhalt, ?_⟩
  · simp only [M.run_add G T d (M.init x), hrun, M.run_of_isHalted G d hhalt, List.append_nil]
  · intro t ht
    by_cases htT : t ≤ T
    · exact le_trans (hspace t htT) hW
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
      simp only [M.run_add G T d' (M.init x), hrun, M.run_of_isHalted G d' hhalt]
      have hsf := hspace T (le_refl T)
      rw [hrun] at hsf
      exact le_trans hsf hW

/-- Sequential composition of two `StepMachine`s: runs `M₁`, transitions in 1 step to
`M₂.init (M₁.result sf₁)`, and runs `M₂`. Output streams concatenate and peak working memory is
`1 + max W₁ W₂`. -/
@[expose]
def StepMachine.comp {n : ℕ} {A B C : Type}
    (M₁ : StepMachine n A B) (M₂ : StepMachine n B C) : StepMachine n A C where
  State := Sum M₁.State M₂.State
  encode
    | .inl s₁ => 0 :: M₁.encode s₁
    | .inr s₂ => 1 :: M₂.encode s₂
  encode_injective := by
    intro a b h
    cases a <;> cases b <;>
      simp only [List.cons.injEq, Nat.zero_ne_one, Nat.one_ne_zero, false_and, true_and] at h
    · exact congrArg Sum.inl (M₁.encode_injective h)
    · exact congrArg Sum.inr (M₂.encode_injective h)
  init x := .inl (M₁.init x)
  isHalted
    | .inl _ => false
    | .inr s₂ => M₂.isHalted s₂
  query
    | .inl s₁ => if M₁.isHalted s₁ then .none else M₁.query s₁
    | .inr s₂ => M₂.query s₂
  transition
    | .inl s₁, ans =>
      if M₁.isHalted s₁ then (.inr (M₂.init (M₁.result s₁)), none)
      else
        let (s₁', o) := M₁.transition s₁ ans
        (.inl s₁', o)
    | .inr s₂, ans =>
      let (s₂', o) := M₂.transition s₂ ans
      (.inr s₂', o)
  result
    | .inl s₁ => M₂.result (M₂.init (M₁.result s₁))
    | .inr s₂ => M₂.result s₂

private theorem StepMachine.comp_run_inl {n : ℕ} {A B C : Type}
    (M₁ : StepMachine n A B) (M₂ : StepMachine n B C) (G : AdjArrayGraph n)
    (k : ℕ) (s₁ : M₁.State)
    (hnot : ∀ t < k, M₁.isHalted (M₁.run G t s₁).1 = false) :
    (M₁.comp M₂).run G k (.inl s₁) = (.inl (M₁.run G k s₁).1, (M₁.run G k s₁).2) := by
  induction k generalizing s₁ with
  | zero => rfl
  | succ k ih =>
    have h0 : M₁.isHalted s₁ = false := hnot 0 (Nat.zero_lt_succ k)
    rw [StepMachine.run_succ_of_not_halted (M₁.comp M₂) G k (show (M₁.comp M₂).isHalted (.inl s₁) =
        false from rfl), StepMachine.run_succ_of_not_halted M₁ G k h0]
    have htr : (M₁.comp M₂).transition (.inl s₁) (G.answer ((M₁.comp M₂).query (.inl s₁))) =
        (.inl (M₁.transition s₁ (G.answer (M₁.query s₁))).1,
          (M₁.transition s₁ (G.answer (M₁.query s₁))).2) := by
      simp only [StepMachine.comp, h0, Bool.false_eq_true, ↓reduceIte]
    rw [htr]
    have hnot' : ∀ t < k, M₁.isHalted (M₁.run G t (M₁.transition s₁ (G.answer (M₁.query s₁))).1).1 =
        false := by
      intro t ht
      have h := hnot (t + 1) (Nat.succ_lt_succ ht)
      rw [StepMachine.run_succ_of_not_halted M₁ G t h0] at h
      generalize htr2 : M₁.transition s₁ (G.answer (M₁.query s₁)) = tr at h ⊢
      rcases tr with ⟨s1', _ | e⟩ <;> exact h
    generalize htr2 : M₁.transition s₁ (G.answer (M₁.query s₁)) = tr at hnot' ⊢
    rcases tr with ⟨s1', _ | e⟩ <;> simp only [ih s1' hnot']

private theorem StepMachine.comp_run_inr {n : ℕ} {A B C : Type}
    (M₁ : StepMachine n A B) (M₂ : StepMachine n B C) (G : AdjArrayGraph n)
    (k : ℕ) (s₂ : M₂.State) :
    (M₁.comp M₂).run G k (.inr s₂) = (.inr (M₂.run G k s₂).1, (M₂.run G k s₂).2) := by
  induction k generalizing s₂ with
  | zero => rfl
  | succ k ih =>
    by_cases hh : M₂.isHalted s₂ = true
    · rw [StepMachine.run_of_isHalted (M₁.comp M₂) G (k + 1) (s := .inr s₂) hh,
        StepMachine.run_of_isHalted M₂ G (k + 1) hh]
    · have hh' : M₂.isHalted s₂ = false := Bool.eq_false_iff.mpr hh
      rw [StepMachine.run_succ_of_not_halted (M₁.comp M₂) G k (s := .inr s₂) hh',
        StepMachine.run_succ_of_not_halted M₂ G k hh']
      have htr : (M₁.comp M₂).transition (.inr s₂) (G.answer ((M₁.comp M₂).query (.inr s₂))) =
          (.inr (M₂.transition s₂ (G.answer (M₂.query s₂))).1,
            (M₂.transition s₂ (G.answer (M₂.query s₂))).2) := rfl
      rw [htr]
      generalize M₂.transition s₂ (G.answer (M₂.query s₂)) = tr
      rcases tr with ⟨s2', _ | e⟩ <;> simp only [ih]

/-- First hitting time of a halted state starting from `s₁`, when `M₁` halts by step `T`. -/
private theorem exists_first_halt {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (G : AdjArrayGraph n) (s : M.State) (T : ℕ) (h : M.isHalted (M.run G T s).1 = true) :
    ∃ t₀ ≤ T, M.isHalted (M.run G t₀ s).1 = true ∧
      ∀ t < t₀, M.isHalted (M.run G t s).1 = false := by
  classical
  let P : ℕ → Prop := fun k ↦ M.isHalted (M.run G k s).1 = true
  have hex : ∃ k, P k := ⟨T, h⟩
  let t₀ := Nat.find hex
  refine ⟨t₀, Nat.find_min' hex h, Nat.find_spec hex, fun t ht ↦ ?_⟩
  exact Bool.eq_false_iff.mpr (Nat.find_min hex ht)

/-- Compositional correctness, time, and working-memory theorem for `StepMachine.comp`. -/
theorem StepMachine.ExecutesWithin.comp {n : ℕ} {A B C : Type}
    {M₁ : StepMachine n A B} {M₂ : StepMachine n B C} {G : AdjArrayGraph n}
    {x : A} {T₁ T₂ W₁ W₂ : ℕ} {sf₁ : M₁.State} {sf₂ : M₂.State}
    {out₁ out₂ : List (Fin n × Fin n)}
    (h₁ : M₁.ExecutesWithin G x T₁ W₁ sf₁ out₁)
    (h₂ : M₂.ExecutesWithin G (M₁.result sf₁) T₂ W₂ sf₂ out₂) :
    (M₁.comp M₂).ExecutesWithin G x (T₁ + 1 + T₂) (max W₁ W₂ + 1) (.inr sf₂) (out₁ ++ out₂) := by
  obtain ⟨hrun₁, hhalt₁, hsp₁⟩ := h₁
  obtain ⟨hrun₂, hhalt₂, hsp₂⟩ := h₂
  have hhaltT₁ : M₁.isHalted (M₁.run G T₁ (M₁.init x)).1 = true := by rw [hrun₁]; exact hhalt₁
  obtain ⟨t₀, ht₀le, ht₀halt, ht₀min⟩ := exists_first_halt M₁ G (M₁.init x) T₁ hhaltT₁
  have hrun_t₀ : M₁.run G t₀ (M₁.init x) = (sf₁, out₁) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀le
    have hadd := M₁.run_add G t₀ d (M₁.init x)
    rw [← hd, hrun₁, M₁.run_of_isHalted G d ht₀halt, List.append_nil] at hadd
    rcases hr : M₁.run G t₀ (M₁.init x) with ⟨s₀, o₀⟩
    rw [hr] at hadd
    exact hadd.symm
  have hcomp_t₀ : (M₁.comp M₂).run G t₀ ((M₁.comp M₂).init x) = (.inl sf₁, out₁) := by
    change (M₁.comp M₂).run G t₀ (.inl (M₁.init x)) = _
    rw [StepMachine.comp_run_inl M₁ M₂ G t₀ (M₁.init x) ht₀min, hrun_t₀]
  have hcomp_step : (M₁.comp M₂).run G 1 (.inl sf₁) = (.inr (M₂.init (M₁.result sf₁)), []) := by
    simp [StepMachine.run, StepMachine.comp, hhalt₁]
  have hcomp_total :
      (M₁.comp M₂).run G (t₀ + 1 + T₂) ((M₁.comp M₂).init x) = (.inr sf₂, out₁ ++ out₂) := by
    rw [StepMachine.run_add, StepMachine.run_add, hcomp_t₀, hcomp_step, StepMachine.comp_run_inr,
      hrun₂, List.append_nil]
  have hexec_tight :
      (M₁.comp M₂).ExecutesWithin G x (t₀ + 1 + T₂) (max W₁ W₂ + 1) (.inr sf₂) (out₁ ++ out₂) := by
    refine ⟨hcomp_total, hhalt₂, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ t₀
    · have hnot' : ∀ k < t, M₁.isHalted (M₁.run G k (M₁.init x)).1 = false :=
        fun k hk ↦ ht₀min k (lt_of_lt_of_le hk hle)
      change (M₁.comp M₂).wordSize ((M₁.comp M₂).run G t (.inl (M₁.init x))).1 ≤ max W₁ W₂ + 1
      rw [StepMachine.comp_run_inl M₁ M₂ G t (M₁.init x) hnot']
      have hw : M₁.wordSize (M₁.run G t (M₁.init x)).1 ≤ W₁ := hsp₁ t (le_trans hle ht₀le)
      change (M₁.encode (M₁.run G t (M₁.init x)).1).length + 1 ≤ max W₁ W₂ + 1
      have : (M₁.encode (M₁.run G t (M₁.init x)).1).length ≤ W₁ := hw
      omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t₀ + 1 ≤ t by omega)
      have hst : ((M₁.comp M₂).run G (t₀ + 1 + k) ((M₁.comp M₂).init x)).1 =
          .inr (M₂.run G k (M₂.init (M₁.result sf₁))).1 := by
        rw [StepMachine.run_add, StepMachine.run_add, hcomp_t₀, hcomp_step,
          StepMachine.comp_run_inr]
      rw [hst]
      have hw : M₂.wordSize (M₂.run G k (M₂.init (M₁.result sf₁))).1 ≤ W₂ := hsp₂ k (by omega)
      change (M₂.encode (M₂.run G k (M₂.init (M₁.result sf₁))).1).length + 1 ≤ max W₁ W₂ + 1
      have : (M₂.encode (M₂.run G k (M₂.init (M₁.result sf₁))).1).length ≤ W₂ := hw
      omega
  exact hexec_tight.mono (by omega) (le_refl _)

/-- Iterative loop combinator for a `StepMachine`: repeatedly executes `body`, restarting in
1 step when `body.result sf = some x'`, and halting when `body.result sf = none`. Uses the exact
same working-memory state and word size as `body`. -/
@[expose]
def StepMachine.loopUnit {n : ℕ} {A : Type} (body : StepMachine n A (Option A)) :
    StepMachine n A Unit where
  State := body.State
  encode := body.encode
  encode_injective := body.encode_injective
  init := body.init
  isHalted s := body.isHalted s && (body.result s).isNone
  query s := if body.isHalted s then .none else body.query s
  transition s ans :=
    if body.isHalted s then
      match body.result s with
      | some x' => (body.init x', none)
      | none => (s, none)
    else body.transition s ans
  result _ := ()

private theorem StepMachine.loopUnit_run_before_halt {n : ℕ} {A : Type}
    (body : StepMachine n A (Option A)) (G : AdjArrayGraph n) (k : ℕ) (s : body.State)
    (hnot : ∀ t < k, body.isHalted (body.run G t s).1 = false) :
    body.loopUnit.run G k s = body.run G k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have h0 : body.isHalted s = false := hnot 0 (Nat.zero_lt_succ k)
    have hl0 : body.loopUnit.isHalted s = false := by
      simp [StepMachine.loopUnit, h0]
    rw [StepMachine.run_succ_of_not_halted body.loopUnit G k hl0,
      StepMachine.run_succ_of_not_halted body G k h0]
    have htr : body.loopUnit.transition s (G.answer (body.loopUnit.query s)) =
        body.transition s (G.answer (body.query s)) := by
      simp only [StepMachine.loopUnit, h0, Bool.false_eq_true, ↓reduceIte]
    rw [htr]
    have hnot' : ∀ t < k,
        body.isHalted (body.run G t (body.transition s (G.answer (body.query s))).1).1 = false := by
      intro t ht
      have h := hnot (t + 1) (Nat.succ_lt_succ ht)
      rw [StepMachine.run_succ_of_not_halted body G t h0] at h
      generalize htr2 : body.transition s (G.answer (body.query s)) = tr at h ⊢
      rcases tr with ⟨s', _ | e⟩ <;> exact h
    generalize htr2 : body.transition s (G.answer (body.query s)) = tr at hnot' ⊢
    rcases tr with ⟨s', _ | e⟩
    · exact ih s' hnot'
    · dsimp only; rw [ih s' hnot']; rfl

/-- Termination case for `StepMachine.loopUnit`: when `body` halts with `result = none`. -/
theorem StepMachine.ExecutesWithin.loopUnit_done {n : ℕ} {A : Type}
    {body : StepMachine n A (Option A)} {G : AdjArrayGraph n} {x : A}
    {T W : ℕ} {sf : body.State} {out : List (Fin n × Fin n)}
    (h : body.ExecutesWithin G x T W sf out) (hnone : body.result sf = none) :
    body.loopUnit.ExecutesWithin G x T W sf out := by
  obtain ⟨hrun, hhalt, hsp⟩ := h
  have hhaltT : body.isHalted (body.run G T (body.init x)).1 = true := by rw [hrun]; exact hhalt
  obtain ⟨t₀, ht₀le, ht₀halt, ht₀min⟩ := exists_first_halt body G (body.init x) T hhaltT
  have hrun_t₀ : body.run G t₀ (body.init x) = (sf, out) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀le
    have hadd := body.run_add G t₀ d (body.init x)
    rw [← hd, hrun, body.run_of_isHalted G d ht₀halt, List.append_nil] at hadd
    rcases hr : body.run G t₀ (body.init x) with ⟨s₀, o₀⟩
    rw [hr] at hadd
    exact hadd.symm
  have hl_t₀ : body.loopUnit.run G t₀ (body.init x) = (sf, out) := by
    rw [StepMachine.loopUnit_run_before_halt body G t₀ (body.init x) ht₀min, hrun_t₀]
  have hl_halt : body.loopUnit.isHalted sf = true := by
    simp [StepMachine.loopUnit, hhalt, hnone]
  have hexec_t₀ : body.loopUnit.ExecutesWithin G x t₀ W sf out := by
    refine ⟨hl_t₀, hl_halt, fun t ht ↦ ?_⟩
    have hnot' : ∀ k < t, body.isHalted (body.run G k (body.init x)).1 = false :=
      fun k hk ↦ ht₀min k (lt_of_lt_of_le hk ht)
    rw [show body.loopUnit.init x = body.init x from rfl,
      StepMachine.loopUnit_run_before_halt body G t (body.init x) hnot']
    exact hsp t (le_trans ht ht₀le)
  exact hexec_t₀.mono ht₀le (le_refl _)

/-- Iteration step for `StepMachine.loopUnit`: when `body` halts with `result = some x'` and
continuing the loop from `x'` executes within `(T₂, W₂)`, the combined loop executes within
`(T₁ + 1 + T₂, max W₁ W₂)`. -/
theorem StepMachine.ExecutesWithin.loopUnit_step {n : ℕ} {A : Type}
    {body : StepMachine n A (Option A)} {G : AdjArrayGraph n} {x x' : A}
    {T₁ T₂ W₁ W₂ : ℕ} {sf₁ sf₂ : body.State} {out₁ out₂ : List (Fin n × Fin n)}
    (h₁ : body.ExecutesWithin G x T₁ W₁ sf₁ out₁) (hsome : body.result sf₁ = some x')
    (h₂ : body.loopUnit.ExecutesWithin G x' T₂ W₂ sf₂ out₂) :
    body.loopUnit.ExecutesWithin G x (T₁ + 1 + T₂) (max W₁ W₂) sf₂ (out₁ ++ out₂) := by
  obtain ⟨hrun₁, hhalt₁, hsp₁⟩ := h₁
  obtain ⟨hrun₂, hhalt₂, hsp₂⟩ := h₂
  have hhaltT₁ : body.isHalted (body.run G T₁ (body.init x)).1 = true := by rw [hrun₁]; exact hhalt₁
  obtain ⟨t₀, ht₀le, ht₀halt, ht₀min⟩ := exists_first_halt body G (body.init x) T₁ hhaltT₁
  have hrun_t₀ : body.run G t₀ (body.init x) = (sf₁, out₁) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht₀le
    have hadd := body.run_add G t₀ d (body.init x)
    rw [← hd, hrun₁, body.run_of_isHalted G d ht₀halt, List.append_nil] at hadd
    rcases hr : body.run G t₀ (body.init x) with ⟨s₀, o₀⟩
    rw [hr] at hadd
    exact hadd.symm
  have hl_t₀ : body.loopUnit.run G t₀ (body.loopUnit.init x) = (sf₁, out₁) := by
    change body.loopUnit.run G t₀ (body.init x) = _
    rw [StepMachine.loopUnit_run_before_halt body G t₀ (body.init x) ht₀min, hrun_t₀]
  have hl_step : body.loopUnit.run G 1 sf₁ = (body.loopUnit.init x', []) := by
    simp [StepMachine.run, StepMachine.loopUnit, hhalt₁, hsome]
  have hl_total : body.loopUnit.run G (t₀ + 1 + T₂) (body.loopUnit.init x) =
      (sf₂, out₁ ++ out₂) := by
    rw [StepMachine.run_add, StepMachine.run_add, hl_t₀, hl_step, hrun₂, List.append_nil]
    rfl
  have hexec_tight : body.loopUnit.ExecutesWithin G x (t₀ + 1 + T₂) (max W₁ W₂) sf₂
      (out₁ ++ out₂) := by
    refine ⟨hl_total, hhalt₂, fun t ht ↦ ?_⟩
    by_cases hle : t ≤ t₀
    · have hnot' : ∀ k < t, body.isHalted (body.run G k (body.init x)).1 = false :=
        fun k hk ↦ ht₀min k (lt_of_lt_of_le hk hle)
      change body.loopUnit.wordSize (body.loopUnit.run G t (body.init x)).1 ≤ max W₁ W₂
      rw [StepMachine.loopUnit_run_before_halt body G t (body.init x) hnot']
      exact le_trans (hsp₁ t (le_trans hle ht₀le)) (le_max_left _ _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t₀ + 1 ≤ t by omega)
      have hst : (body.loopUnit.run G (t₀ + 1 + k) (body.loopUnit.init x)).1 =
          (body.loopUnit.run G k (body.loopUnit.init x')).1 := by
        rw [StepMachine.run_add, StepMachine.run_add, hl_t₀, hl_step]
      rw [hst]
      exact le_trans (hsp₂ k (by omega)) (le_max_right _ _)
  exact hexec_tight.mono (by omega) (le_refl _)

/-- A standalone read-only, append-only Word-RAM streaming machine solving a problem on
`AdjArrayGraph n` with zero extra input (`Unit`). -/
abbrev ReadOnlyStreamMachine (n : ℕ) := StepMachine n Unit Unit

/-- Evaluation of `M.wordSize s` as `(M.encode s).length`. -/
theorem StepMachine.wordSize_eq {n : ℕ} {In Out : Type} (M : StepMachine n In Out) (s : M.State) :
    M.wordSize s = (M.encode s).length := rfl

/-- Constructor for `StepMachine.ExecutesWithin`. -/
theorem StepMachine.ExecutesWithin.mk {n : ℕ} {In Out : Type} {M : StepMachine n In Out}
    {G : AdjArrayGraph n} {x : In} {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (hrun : M.run G T (M.init x) = (sf, out)) (hhalt : M.isHalted sf = true)
    (hspace : ∀ t ≤ T, M.wordSize (M.run G t (M.init x)).1 ≤ W) :
    M.ExecutesWithin G x T W sf out :=
  ⟨hrun, hhalt, hspace⟩

/-- Extract the run equation from `ExecutesWithin`. -/
theorem StepMachine.ExecutesWithin.run_eq {n : ℕ} {In Out : Type} {M : StepMachine n In Out}
    {G : AdjArrayGraph n} {x : In} {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) :
    M.run G T (M.init x) = (sf, out) := h.1

/-- Extract the halting guarantee from `ExecutesWithin`. -/
theorem StepMachine.ExecutesWithin.isHalted_eq {n : ℕ} {In Out : Type} {M : StepMachine n In Out}
    {G : AdjArrayGraph n} {x : In} {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) :
    M.isHalted sf = true := h.2.1

/-- Extract the working-memory bound from `ExecutesWithin`. -/
theorem StepMachine.ExecutesWithin.wordSize_le {n : ℕ} {In Out : Type} {M : StepMachine n In Out}
    {G : AdjArrayGraph n} {x : In} {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) {t : ℕ} (ht : t ≤ T) :
    M.wordSize (M.run G t (M.init x)).1 ≤ W := h.2.2 t ht

/-- Result extraction of `M₁.comp M₂` on a second-phase state `.inr s₂`. -/
@[simp]
theorem StepMachine.comp_result_inr {n : ℕ} {A B C : Type}
    (M₁ : StepMachine n A B) (M₂ : StepMachine n B C) (s₂ : M₂.State) :
    (M₁.comp M₂).result (.inr s₂) = M₂.result s₂ := rfl

/-- Evaluation of `AdjArrayGraph.row`. -/
theorem AdjArrayGraph.row_eq {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    G.row v = (G.adj v).toList := by rfl

/-- Evaluation of `AdjArrayGraph.mult`. -/
theorem AdjArrayGraph.mult_eq {n : ℕ} (G : AdjArrayGraph n) (u v : Fin n) :
    G.mult u v = (G.row u).count v := by rfl

/-- Evaluation of `AdjArrayGraph.degree`. -/
theorem AdjArrayGraph.degree_eq {n : ℕ} (G : AdjArrayGraph n) (v : Fin n) :
    G.degree v = (G.row v).length + G.mult v v := by rfl

/-- Characterization of `AdjArrayGraph.NoIsolated`. -/
theorem AdjArrayGraph.noIsolated_iff {n : ℕ} (G : AdjArrayGraph n) :
    G.NoIsolated ↔ ∀ v : Fin n, 0 < G.degree v := Iff.rfl

/-- Characterization of `AdjArrayGraph.IsEulerianMultigraph`. -/
theorem AdjArrayGraph.isEulerianMultigraph_iff {n : ℕ} (G : AdjArrayGraph n) :
    G.IsEulerianMultigraph ↔
      2 ≤ n ∧ G.NoIsolated ∧ G.toGraph.Connected ∧ G.toGraph.IsEven := Iff.rfl

/-- Characterization of `IsEulerianTourStream`. -/
theorem isEulerianTourStream_iff {n : ℕ} (G : AdjArrayGraph n) (tour : List (Fin n × Fin n)) :
    IsEulerianTourStream G tour ↔
      ∃ u : Fin n, IsValidWalk tour u u ∧ ∀ x y : Fin n, edgeCount tour x y = G.mult x y :=
  Iff.rfl

/-- Characterization of `IsEulerianWalkStream`. -/
theorem isEulerianWalkStream_iff {n : ℕ} (G : AdjArrayGraph n) (s t : Fin n)
    (trail : List (Fin n × Fin n)) :
    IsEulerianWalkStream G s t trail ↔
      IsValidWalk trail s t ∧ ∀ x y : Fin n, edgeCount trail x y = G.mult x y := Iff.rfl

/-- Characterization of `IsSkeleton`. -/
theorem isSkeleton_iff {n : ℕ} (G : AdjArrayGraph n) (S : List (Fin n × Fin n)) :
    IsSkeleton G S ↔
      ∃ u : Fin n, IsValidWalk S u u ∧ (∀ x y : Fin n, edgeCount S x y ≤ G.mult x y) ∧
        (∀ v : Fin n, v ∈ walkVertices u S) ∧ S.length ≤ 2 * n := Iff.rfl

/-- Evaluation of `walkVertices` on the empty walk. -/
@[simp]
theorem walkVertices_nil {n : ℕ} (u : Fin n) : walkVertices u [] = [u] := by rfl

/-- Evaluation of `walkVertices` on a cons step. -/
@[simp]
theorem walkVertices_cons {n : ℕ} (u a b : Fin n) (rest : List (Fin n × Fin n)) :
    walkVertices u ((a, b) :: rest) = u :: walkVertices b rest := by rfl

/-- Evaluation of `edgeCount` via `pairEdgeCount`. -/
theorem edgeCount_eq_pairEdgeCount {n : ℕ} (l : List (Fin n × Fin n)) (x y : Fin n) :
    edgeCount l x y = pairEdgeCount l s(x, y) := by rfl

/-- Evaluation of `pairEdgeCount` as a list count over mapped unordered pairs. -/
theorem pairEdgeCount_eq_count_map {n : ℕ} (l : List (Fin n × Fin n)) (p : Sym2 (Fin n)) :
    pairEdgeCount l p = (l.map fun e ↦ s(e.1, e.2)).count p := by rfl

/-- `edgeCount l x y > 0` if and only if `l` contains an edge with endpoints `{x, y}`. -/
theorem edgeCount_pos_iff {n : ℕ} (l : List (Fin n × Fin n)) (x y : Fin n) :
    0 < edgeCount l x y ↔ ∃ e ∈ l, s(e.1, e.2) = s(x, y) := by
  rw [edgeCount, pairEdgeCount, List.count_pos_iff, List.mem_map]

/-- `edgeCount` on a cons step. -/
@[simp]
theorem edgeCount_cons {n : ℕ} (e : Fin n × Fin n) (l : List (Fin n × Fin n)) (x y : Fin n) :
    edgeCount (e :: l) x y = edgeCount l x y + if s(e.1, e.2) = s(x, y) then 1 else 0 :=
  pairEdgeCount_cons e l s(x, y)

/-- Frame a `StepMachine` with read-only side context `C` whose words are explicitly charged in
working memory (`encodeList (encC c) ++ M.encode s`). -/
@[expose]
def StepMachine.carry {n : ℕ} {In Out : Type} (M : StepMachine n In Out)
    (C : Type) (encC : C → List ℕ) (hInjC : Function.Injective encC) :
    StepMachine n (C × In) (C × Out) where
  State := C × M.State
  encode s := encodeList (encC s.1) ++ M.encode s.2
  encode_injective := by
    intro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ h
    obtain ⟨hc, hs⟩ := encodeList_append_inj h
    exact Prod.ext (hInjC hc) (M.encode_injective hs)
  init p := (p.1, M.init p.2)
  isHalted s := M.isHalted s.2
  query s := M.query s.2
  transition s a :=
    let tr := M.transition s.2 a
    ((s.1, tr.1), tr.2)
  result s := (s.1, M.result s.2)

private theorem StepMachine.carry_run {n : ℕ} {In Out C : Type} (M : StepMachine n In Out)
    (encC : C → List ℕ) (hInjC : Function.Injective encC) (G : AdjArrayGraph n)
    (k : ℕ) (c : C) (s : M.State) :
    (M.carry C encC hInjC).run G k (c, s) =
      let r := M.run G k s
      ((c, r.1), r.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    by_cases hh : M.isHalted s = true
    · rw [StepMachine.run_of_isHalted (M.carry C encC hInjC) G (k + 1) (s := (c, s)) hh,
        StepMachine.run_of_isHalted M G (k + 1) hh]
      rfl
    · have hnot : M.isHalted s = false := Bool.eq_false_iff.mpr hh
      rw [StepMachine.run_succ_of_not_halted (M.carry C encC hInjC) G k (s := (c, s)) hnot,
        StepMachine.run_succ_of_not_halted M G k hnot]
      have htr : (M.carry C encC hInjC).transition (c, s)
          (G.answer ((M.carry C encC hInjC).query (c, s))) =
          ((c, (M.transition s (G.answer (M.query s))).1),
            (M.transition s (G.answer (M.query s))).2) := rfl
      rw [htr]
      generalize M.transition s (G.answer (M.query s)) = tr
      rcases tr with ⟨s', _ | e⟩
      · exact ih s'
      · dsimp only; rw [ih]; rfl

/-- Execution bound for `StepMachine.carry`: charges `(encC c).length + 1` words for the side
context at every step. -/
theorem StepMachine.ExecutesWithin.carry {n : ℕ} {In Out C : Type}
    {M : StepMachine n In Out} (encC : C → List ℕ) (hInjC : Function.Injective encC)
    {G : AdjArrayGraph n} {c : C} {x : In} {T W B_C : ℕ} {sf : M.State}
    {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) (hC : (encC c).length ≤ B_C) :
    (M.carry C encC hInjC).ExecutesWithin G (c, x) T (B_C + 1 + W) (c, sf) out := by
  obtain ⟨hrun, hhalt, hsp⟩ := h
  refine ⟨?_, hhalt, fun t ht ↦ ?_⟩
  · change (M.carry C encC hInjC).run G T (c, M.init x) = ((c, sf), out)
    rw [StepMachine.carry_run, hrun]
  · change (encodeList (encC ((M.carry C encC hInjC).run G t (c, M.init x)).1.1) ++
      M.encode ((M.carry C encC hInjC).run G t (c, M.init x)).1.2).length ≤ B_C + 1 + W
    rw [StepMachine.carry_run]
    simp only [List.length_append, length_encodeList]
    have hw := hsp t ht
    rw [StepMachine.wordSize_eq] at hw
    omega

/-- Pre-compose a `StepMachine` with an `O(1)` input wiring map `f : In₁ → In₂`. -/
@[expose]
def StepMachine.preMap {n : ℕ} {In₁ In₂ Out : Type}
    (M : StepMachine n In₂ Out) (f : In₁ → In₂) : StepMachine n In₁ Out where
  State := M.State
  encode := M.encode
  encode_injective := M.encode_injective
  init x := M.init (f x)
  isHalted := M.isHalted
  query := M.query
  transition := M.transition
  result := M.result

private theorem StepMachine.preMap_run {n : ℕ} {In₁ In₂ Out : Type}
    (M : StepMachine n In₂ Out) (f : In₁ → In₂) (G : AdjArrayGraph n) (k : ℕ) (s : M.State) :
    (M.preMap f).run G k s = M.run G k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    by_cases hh : M.isHalted s = true
    · rw [StepMachine.run_of_isHalted (M.preMap f) G (k + 1) (s := s) hh,
        StepMachine.run_of_isHalted M G (k + 1) hh]; rfl
    · have hnot : M.isHalted s = false := Bool.eq_false_iff.mpr hh
      rw [StepMachine.run_succ_of_not_halted (M.preMap f) G k (s := s) hnot,
        StepMachine.run_succ_of_not_halted M G k hnot]
      have htr : (M.preMap f).transition s (G.answer ((M.preMap f).query s)) =
          M.transition s (G.answer (M.query s)) := rfl
      rw [htr]; generalize M.transition s (G.answer (M.query s)) = tr
      rcases tr with ⟨s', _ | e⟩
      · exact ih s'
      · dsimp only; rw [ih]; rfl

/-- Execution bound for `StepMachine.preMap`. -/
theorem StepMachine.ExecutesWithin.preMap {n : ℕ} {In₁ In₂ Out : Type}
    {M : StepMachine n In₂ Out} (f : In₁ → In₂) {G : AdjArrayGraph n} {x : In₁}
    {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G (f x) T W sf out) :
    (M.preMap f).ExecutesWithin G x T W sf out := by
  obtain ⟨hrun, hhalt, hsp⟩ := h
  refine ⟨?_, hhalt, fun t ht ↦ ?_⟩
  · change (M.preMap f).run G T (M.init (f x)) = (sf, out)
    rw [StepMachine.preMap_run, hrun]
  · change M.wordSize ((M.preMap f).run G t (M.init (f x))).1 ≤ W
    rw [StepMachine.preMap_run]
    exact hsp t ht

/-- Post-compose a `StepMachine` with an `O(1)` output projection/wiring map `g : Out₁ → Out₂`. -/
@[expose]
def StepMachine.postMap {n : ℕ} {In Out₁ Out₂ : Type}
    (M : StepMachine n In Out₁) (g : Out₁ → Out₂) : StepMachine n In Out₂ where
  State := M.State
  encode := M.encode
  encode_injective := M.encode_injective
  init := M.init
  isHalted := M.isHalted
  query := M.query
  transition := M.transition
  result s := g (M.result s)

private theorem StepMachine.postMap_run {n : ℕ} {In Out₁ Out₂ : Type}
    (M : StepMachine n In Out₁) (g : Out₁ → Out₂) (G : AdjArrayGraph n) (k : ℕ) (s : M.State) :
    (M.postMap g).run G k s = M.run G k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    by_cases hh : M.isHalted s = true
    · rw [StepMachine.run_of_isHalted (M.postMap g) G (k + 1) (s := s) hh,
        StepMachine.run_of_isHalted M G (k + 1) hh]; rfl
    · have hnot : M.isHalted s = false := Bool.eq_false_iff.mpr hh
      rw [StepMachine.run_succ_of_not_halted (M.postMap g) G k (s := s) hnot,
        StepMachine.run_succ_of_not_halted M G k hnot]
      have htr : (M.postMap g).transition s (G.answer ((M.postMap g).query s)) =
          M.transition s (G.answer (M.query s)) := rfl
      rw [htr]; generalize M.transition s (G.answer (M.query s)) = tr
      rcases tr with ⟨s', _ | e⟩
      · exact ih s'
      · dsimp only; rw [ih]; rfl

/-- Execution bound for `StepMachine.postMap`. -/
theorem StepMachine.ExecutesWithin.postMap {n : ℕ} {In Out₁ Out₂ : Type}
    {M : StepMachine n In Out₁} (g : Out₁ → Out₂) {G : AdjArrayGraph n} {x : In}
    {T W : ℕ} {sf : M.State} {out : List (Fin n × Fin n)}
    (h : M.ExecutesWithin G x T W sf out) :
    (M.postMap g).ExecutesWithin G x T W sf out := by
  obtain ⟨hrun, hhalt, hsp⟩ := h
  refine ⟨?_, hhalt, fun t ht ↦ ?_⟩
  · change (M.postMap g).run G T (M.init x) = (sf, out)
    rw [StepMachine.postMap_run, hrun]
  · change M.wordSize ((M.postMap g).run G t (M.init x)).1 ≤ W
    rw [StepMachine.postMap_run]
    exact hsp t ht

end WordRAM

end Papers.arxiv_2608_19081
