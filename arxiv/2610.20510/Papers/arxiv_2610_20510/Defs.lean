/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, "Claw-Free and Line Graph Edge
   Deletion on Block Graphs", arXiv:2610.20510 (v1), https://arxiv.org/abs/2610.20510. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence

/-!
# Core Definitions and Block-Graph Foundations for Claw-Free and Line Graph Edge Deletion

Formalizes the foundational definitions, target graph classes, edge-deletion optimum quantities,
general inequality chain (Equation (1)), finite block decomposition, pairwise nonadjacency across
distinct blocks (Lemma 1), and the common selection problem definitions (Section 4, Definition 1
and Equation (4)) from:

- Rajat Adak, *"Claw-Free and Line Graph Edge Deletion on Block Graphs"*, `arXiv:2610.20510v1`.

All statements use the canonical `SimpleGraph` (`Mathlib`), `SimpleGraph.IsBlock` (`TauCeti`),
`SimpleGraph.IsBlockGraph` (`PaperLib.Combinatorics.TotalMutualVisibility.Convexity`),
`SimpleGraph.IsClawFree` (`PaperLib.Combinatorics.SimpleGraph.OddIndependence`),
`SimpleGraph.diamondGraph` (`PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`), and
`SimpleGraph.lineGraph` (`Mathlib.Combinatorics.SimpleGraph.LineGraph`) carriers under standard
Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2610_20510

open SimpleGraph Set Finset
open scoped BigOperators

universe u

variable {V : Type u}

/-! ### 1. Target Graph Classes: Claw-Free, Star-Free, Diamond-Free, and Line Graphs -/

/-- A simple graph `G` is **$K_{1,r+1}$-free** (or $r$-star-free, Section 8) if no vertex has
`r + 1` pairwise nonadjacent neighbors, i.e., `G.IndepSetFreeOn (G.neighborSet v) (r + 1)` for every
vertex `v`. For `r = 2`, this coincides with `G.IsClawFree`. -/
def IsStarFree (r : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) (r + 1)

theorem isStarFree_def (r : ℕ) (G : SimpleGraph V) :
    IsStarFree r G = ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) (r + 1) := rfl

@[simp] theorem isStarFree_iff (r : ℕ) (G : SimpleGraph V) :
    IsStarFree r G ↔ ∀ v : V, G.IndepSetFreeOn (G.neighborSet v) (r + 1) := Iff.rfl

/-- For `r = 2`, `IsStarFree 2 G` is equivalent to `G.IsClawFree` (Section 8, line 489). -/
theorem isStarFree_two_iff_isClawFree (G : SimpleGraph V) : IsStarFree 2 G ↔ G.IsClawFree := Iff.rfl

/-- `IsStarFree r G` holds if and only if `G` contains no induced copy of the star
$K_{1,r+1} = \mathrm{completeBipartiteGraph}\;(\mathrm{Fin}\;1)\;(\mathrm{Fin}\;(r+1))$
(Section 1, line 51; Section 8, line 488). -/
theorem isStarFree_iff_isEmpty_embedding_completeBipartiteGraph (r : ℕ) (G : SimpleGraph V) :
    IsStarFree r G ↔ IsEmpty (completeBipartiteGraph (Fin 1) (Fin (r + 1)) ↪g G) := by
  classical
  constructor
  · intro hG
    refine ⟨fun f ↦ ?_⟩
    let v : V := f (Sum.inl 0)
    let g : Fin (r + 1) ↪ V := ⟨fun i ↦ f (Sum.inr i), fun i j hij ↦ Sum.inr.inj (f.injective hij)⟩
    let t : Finset V := Finset.univ.map g
    have ht_sub : (t : Set V) ⊆ G.neighborSet v := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      exact f.map_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)
    have ht_indep : G.IsNIndepSet (r + 1) t := by
      refine ⟨fun x hx y hy hxy hadj ↦ ?_, by simp [t]⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      have hcb := f.map_adj_iff.mp hadj
      simp [completeBipartiteGraph] at hcb
    exact hG v ht_sub ht_indep
  · intro hempty v t ht hnt
    obtain ⟨e⟩ : Nonempty (Fin (r + 1) ≃ t) := by
      refine Nonempty.intro ?_
      exact (Fintype.equivOfCardEq (by simp [hnt.2]))
    let fn : Fin 1 ⊕ Fin (r + 1) → V := fun x ↦
      match x with
      | Sum.inl _ => v
      | Sum.inr i => (e i : V)
    have hinj : Function.Injective fn := by
      rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subsingleton.elim i j)
      · exact ((ht (e j).2).ne h).elim
      · exact ((ht (e i).2).ne h.symm).elim
      · exact congrArg Sum.inr (e.injective (Subtype.ext h))
    refine hempty.false ⟨⟨fn, hinj⟩, ?_⟩
    rintro (i | i) (j | j)
    · simp [fn, completeBipartiteGraph]
    · simp [fn, completeBipartiteGraph, show G.Adj v (e j : V) from ht (e j).2]
    · simp [fn, completeBipartiteGraph, show G.Adj (e i : V) v from (ht (e i).2).symm]
    · simp only [fn, completeBipartiteGraph, Function.Embedding.coeFn_mk, Sum.isLeft_inr,
        Sum.isRight_inr, Bool.false_eq_true, and_false, false_and, or_self, iff_false]
      intro hadj
      exact hnt.1 (e i).2 (e j).2 hadj.ne hadj

/-- `G.IsClawFree` holds if and only if `G` contains no induced claw $K_{1,3}$
(Section 1, line 51). -/
theorem isClawFree_iff_isEmpty_embedding_completeBipartiteGraph (G : SimpleGraph V) :
    G.IsClawFree ↔ IsEmpty (completeBipartiteGraph (Fin 1) (Fin 3) ↪g G) :=
  isStarFree_iff_isEmpty_embedding_completeBipartiteGraph 2 G

/-- Graph isomorphisms preserve $K_{1,r+1}$-freeness. -/
theorem isStarFree_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} (hG : IsStarFree r G) : IsStarFree r H := by
  rw [isStarFree_iff] at hG ⊢; intro w t ht hnt
  let t' : Finset V := t.map e.symm.toEquiv.toEmbedding
  refine hG (e.symm w) (t := t') (fun _ hx ↦ ?_) ⟨fun _ hx _ hy hxy hadj ↦ ?_,
    by simpa [t'] using hnt.2⟩
  · obtain ⟨y, hy, rfl⟩ := by simpa [t'] using hx
    exact e.symm.map_adj_iff.mpr (ht hy)
  · obtain ⟨a, ha, rfl⟩ := by simpa [t'] using hx
    obtain ⟨b, hb, rfl⟩ := by simpa [t'] using hy
    exact hnt.1 ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)

/-- The empty graph `⊥` is $K_{1,r+1}$-free for every `r`. -/
theorem isStarFree_bot (r : ℕ) : IsStarFree r (⊥ : SimpleGraph V) := by
  rw [isStarFree_iff]; intro v t ht hnt
  have hsub : (t : Set V) ⊆ (∅ : Set V) := by simpa using ht
  have htempty : t = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hsub)
  have hcard := hnt.card_eq; rw [htempty, Finset.card_empty] at hcard; omega

/-- The empty graph `⊥` is claw-free. -/
theorem isClawFree_bot : (⊥ : SimpleGraph V).IsClawFree :=
  (isStarFree_two_iff_isClawFree (⊥ : SimpleGraph V)).mp (isStarFree_bot 2)

/-- A simple graph `G` is **diamond-free** (Section 4, Corollary 1) if it contains no induced copy
of `SimpleGraph.diamondGraph` ($K_4$ minus one edge). -/
def IsDiamondFree (G : SimpleGraph V) : Prop := IsEmpty (SimpleGraph.diamondGraph ↪g G)

theorem isDiamondFree_def (G : SimpleGraph V) :
    IsDiamondFree G = IsEmpty (SimpleGraph.diamondGraph ↪g G) := rfl

@[simp] theorem isDiamondFree_iff (G : SimpleGraph V) :
    IsDiamondFree G ↔ IsEmpty (SimpleGraph.diamondGraph ↪g G) := Iff.rfl

theorem isDiamondFree_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsDiamondFree G) : IsDiamondFree H := by
  rw [isDiamondFree_iff] at hG ⊢; exact ⟨fun f ↦ hG.false (e.symm.toEmbedding.comp f)⟩

/-- A simple graph `G` is **claw-and-diamond-free** (Section 4, Corollary 1) if it is both
claw-free and diamond-free. -/
def IsClawDiamondFree (G : SimpleGraph V) : Prop := G.IsClawFree ∧ IsDiamondFree G

theorem isClawDiamondFree_def (G : SimpleGraph V) :
    IsClawDiamondFree G = (G.IsClawFree ∧ IsDiamondFree G) := rfl

@[simp] theorem isClawDiamondFree_iff (G : SimpleGraph V) :
    IsClawDiamondFree G ↔ G.IsClawFree ∧ IsDiamondFree G := Iff.rfl

theorem IsClawDiamondFree.isClawFree {G : SimpleGraph V} (h : IsClawDiamondFree G) :
    G.IsClawFree := h.1

theorem IsClawDiamondFree.isDiamondFree {G : SimpleGraph V} (h : IsClawDiamondFree G) :
    IsDiamondFree G := h.2

theorem isDiamondFree_bot : IsDiamondFree (⊥ : SimpleGraph V) := by
  rw [isDiamondFree_iff]; refine ⟨fun f ↦ ?_⟩
  have hadj : SimpleGraph.diamondGraph.Adj 0 1 := by rw [SimpleGraph.diamondGraph_adj]; decide
  exact f.map_adj_iff.mpr hadj

theorem isClawDiamondFree_bot : IsClawDiamondFree (⊥ : SimpleGraph V) :=
  ⟨isClawFree_bot, isDiamondFree_bot⟩

/-- A simple graph `G` on `V : Type u` is a **line graph** (Section 1) if `G ≃g R.lineGraph` for
some root graph `R : SimpleGraph W`. -/
def IsLineGraph (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (R : SimpleGraph W), Nonempty (G ≃g R.lineGraph)

theorem isLineGraph_def (G : SimpleGraph V) :
    IsLineGraph G = ∃ (W : Type u) (R : SimpleGraph W), Nonempty (G ≃g R.lineGraph) := rfl

@[simp] theorem isLineGraph_iff (G : SimpleGraph V) :
    IsLineGraph G ↔ ∃ (W : Type u) (R : SimpleGraph W), Nonempty (G ≃g R.lineGraph) := Iff.rfl

/-- A simple graph `G` on `V : Type u` is the **line graph of a forest** (Section 1.1) if
`G ≃g F.lineGraph` for some acyclic root graph (forest) `F : SimpleGraph W`. -/
def IsLineGraphOfForest (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (F : SimpleGraph W), F.IsAcyclic ∧ Nonempty (G ≃g F.lineGraph)

theorem isLineGraphOfForest_def (G : SimpleGraph V) :
    IsLineGraphOfForest G =
      ∃ (W : Type u) (F : SimpleGraph W), F.IsAcyclic ∧ Nonempty (G ≃g F.lineGraph) := rfl

@[simp] theorem isLineGraphOfForest_iff (G : SimpleGraph V) :
    IsLineGraphOfForest G ↔
      ∃ (W : Type u) (F : SimpleGraph W), F.IsAcyclic ∧ Nonempty (G ≃g F.lineGraph) := Iff.rfl

/-- Every line graph of a forest is a line graph (Section 1.1, line 69). -/
theorem IsLineGraphOfForest.isLineGraph {G : SimpleGraph V} (h : IsLineGraphOfForest G) :
    IsLineGraph G := by
  rcases (isLineGraphOfForest_iff G).mp h with ⟨W, F, _, hIso⟩
  exact (isLineGraph_iff G).mpr ⟨W, F, hIso⟩

/-! ### 2. Every Line Graph is Claw-Free; Every Line Graph of a Forest is Diamond-Free -/

/-- The edges of `R` incident to a fixed vertex `x` form a clique in `R.lineGraph`
(Section 1, line 51). -/
theorem isClique_incidentEdges_lineGraph {W : Type*} (R : SimpleGraph W) (x : W) :
    R.lineGraph.IsClique {e : R.edgeSet | x ∈ (e : Sym2 W)} :=
  fun _ he₁ _ he₂ hne ↦ SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, x, he₁, he₂⟩

/-- Every line graph `R.lineGraph` is claw-free: the neighbors of an edge `xy` in `R.lineGraph` are
covered by the two cliques of edges incident to `x` and edges incident to `y`
(Section 1, line 51). -/
theorem isClawFree_lineGraph {W : Type*} (R : SimpleGraph W) : R.lineGraph.IsClawFree := by
  rintro ⟨e_val, he⟩; induction e_val using Sym2.ind with | h x y =>
  let C : Fin 2 → Set R.edgeSet :=
    ![{e' : R.edgeSet | x ∈ (e' : Sym2 W)}, {e' : R.edgeSet | y ∈ (e' : Sym2 W)}]
  have hC : ∀ i : Fin 2, R.lineGraph.IsClique (C i) := fun i ↦ by
    fin_cases i <;> exact isClique_incidentEdges_lineGraph R _
  have hsub : R.lineGraph.neighborSet ⟨s(x, y), he⟩ ⊆ ⋃ i : Fin 2, C i := fun e' he' ↦ by
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.lineGraph_adj_iff_exists] at he'
    rcases he' with ⟨_, z, hz1, hz2⟩
    rcases Sym2.mem_iff.mp hz1 with rfl | rfl
    · exact Set.mem_iUnion.mpr ⟨0, hz2⟩
    · exact Set.mem_iUnion.mpr ⟨1, hz2⟩
  simpa using SimpleGraph.indepSetFreeOn_neighborSet_of_subset_iUnion_isClique hC hsub

/-- Any graph isomorphic to a line graph is claw-free (Section 1, line 51). -/
theorem IsLineGraph.isClawFree {G : SimpleGraph V} (h : IsLineGraph G) : G.IsClawFree := by
  rcases (isLineGraph_iff G).mp h with ⟨W, R, ⟨e⟩⟩
  exact (SimpleGraph.Iso.isClawFree_iff e).mpr (isClawFree_lineGraph R)

/-- An acyclic graph `F` contains no triangle. -/
theorem IsAcyclic.not_triangle {W : Type*} {F : SimpleGraph W} (hF : F.IsAcyclic)
    {x y z : W} (hxy : F.Adj x y) (hyz : F.Adj y z) (hxz : F.Adj x z) : False := by
  obtain ⟨c⟩ := hF.colorable_two
  have h1 := Fin.val_ne_of_ne (c.valid hxy)
  have h2 := Fin.val_ne_of_ne (c.valid hyz)
  have h3 := Fin.val_ne_of_ne (c.valid hxz)
  have := (c x).isLt; have := (c y).isLt; have := (c z).isLt; omega

/-- In an acyclic graph `F`, if two distinct edges `e₁, e₂` meet at `x`, then any edge `e₃`
adjacent to both `e₁` and `e₂` in `F.lineGraph` must also contain `x` (Section 4, line 302). -/
theorem mem_of_adj_lineGraph_of_isAcyclic {W : Type*} {F : SimpleGraph W} (hF : F.IsAcyclic)
    {e₁ e₂ e₃ : F.edgeSet} {x : W} (hne : e₁ ≠ e₂)
    (hx₁ : x ∈ (e₁ : Sym2 W)) (hx₂ : x ∈ (e₂ : Sym2 W))
    (h13 : F.lineGraph.Adj e₁ e₃) (h23 : F.lineGraph.Adj e₂ e₃) :
    x ∈ (e₃ : Sym2 W) := by
  obtain ⟨y, hy₁⟩ := Sym2.mem_iff_exists.mp hx₁
  obtain ⟨z, hz₂⟩ := Sym2.mem_iff_exists.mp hx₂
  have hxy : F.Adj x y := by have h := e₁.2; rwa [hy₁, SimpleGraph.mem_edgeSet] at h
  have hxz : F.Adj x z := by have h := e₂.2; rwa [hz₂, SimpleGraph.mem_edgeSet] at h
  have hyz_ne : y ≠ z := fun h_eq ↦ hne (Subtype.ext (by rw [hy₁, hz₂, h_eq]))
  by_contra hx₃
  rcases SimpleGraph.lineGraph_adj_iff_exists.mp h13 with ⟨_, u, hu1, hu3⟩
  rcases SimpleGraph.lineGraph_adj_iff_exists.mp h23 with ⟨_, v, hv2, hv3⟩
  rw [hy₁, Sym2.mem_iff] at hu1; rw [hz₂, Sym2.mem_iff] at hv2
  have huy : u = y := hu1.resolve_left fun h ↦ hx₃ (h ▸ hu3)
  have hvz : v = z := hv2.resolve_left fun h ↦ hx₃ (h ▸ hv3)
  subst u v
  obtain ⟨w, hw₃⟩ := Sym2.mem_iff_exists.mp hu3
  have hzw : z = w := by rw [hw₃, Sym2.mem_iff] at hv3; exact hv3.resolve_left (hyz_ne ·.symm)
  subst w
  have hyz : F.Adj y z := by have h := e₃.2; rwa [hw₃, SimpleGraph.mem_edgeSet] at h
  exact IsAcyclic.not_triangle hF hxy hyz hxz

/-- In the line graph of a forest `F`, the common neighbors of any adjacent pair of vertices form a
clique (Section 4, proof of Corollary 1, line 303). -/
theorem isClique_commonNeighbors_lineGraph_of_isAcyclic {W : Type*} {F : SimpleGraph W}
    (hF : F.IsAcyclic) {e₁ e₂ : F.edgeSet} (hadj : F.lineGraph.Adj e₁ e₂) :
    F.lineGraph.IsClique (F.lineGraph.neighborSet e₁ ∩ F.lineGraph.neighborSet e₂) := by
  obtain ⟨hne, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  exact fun a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ hab ↦ isClique_incidentEdges_lineGraph F x
    (mem_of_adj_lineGraph_of_isAcyclic hF hne hx₁ hx₂ ha1 ha2)
    (mem_of_adj_lineGraph_of_isAcyclic hF hne hx₁ hx₂ hb1 hb2) hab

/-- The line graph of any forest is diamond-free (Section 4, proof of Corollary 1, line 303). -/
theorem isDiamondFree_lineGraph_of_isAcyclic {W : Type*} {F : SimpleGraph W} (hF : F.IsAcyclic) :
    IsDiamondFree F.lineGraph := by
  rw [isDiamondFree_iff]; refine ⟨fun f ↦ ?_⟩
  have h12 : SimpleGraph.diamondGraph.Adj 1 2 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have h10 : SimpleGraph.diamondGraph.Adj 1 0 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have h20 : SimpleGraph.diamondGraph.Adj 2 0 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have h13 : SimpleGraph.diamondGraph.Adj 1 3 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have h23 : SimpleGraph.diamondGraph.Adj 2 3 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have h03 : ¬ SimpleGraph.diamondGraph.Adj 0 3 := by rw [SimpleGraph.diamondGraph_adj]; decide
  have hcl := isClique_commonNeighbors_lineGraph_of_isAcyclic hF (f.map_adj_iff.mpr h12)
  exact h03 (f.map_adj_iff.mp (hcl ⟨f.map_adj_iff.mpr h10, f.map_adj_iff.mpr h20⟩
    ⟨f.map_adj_iff.mpr h13, f.map_adj_iff.mpr h23⟩ (f.injective.ne (by decide))))

/-- Every line graph of a forest is both claw-free and diamond-free
(Section 4, proof of Corollary 1, line 303). -/
theorem IsLineGraphOfForest.isClawDiamondFree {G : SimpleGraph V} (h : IsLineGraphOfForest G) :
    IsClawDiamondFree G := by
  rcases (isLineGraphOfForest_iff G).mp h with ⟨W, F, hF, ⟨e⟩⟩
  exact ⟨h.isLineGraph.isClawFree,
    isDiamondFree_of_iso e.symm (isDiamondFree_lineGraph_of_isAcyclic hF)⟩

/-! ### 3. Edge-Deletion Optima and Kept-Edge Duals (Section 1.1 & Section 2) -/

/-- For a graph property `P` and a simple graph `G`, `minEdgeDeletion P G` is the minimum
number of edges `|D|` (`D ⊆ E(G)`) whose deletion `G - D` produces a spanning subgraph satisfying
`P` (Section 1.1, lines 56–68). -/
noncomputable def minEdgeDeletion (P : SimpleGraph V → Prop) (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : Finset (Sym2 V),
    (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
    P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) ∧
    D.card = k}

theorem minEdgeDeletion_def (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    minEdgeDeletion P G =
      sInf {k : ℕ | ∃ D : Finset (Sym2 V),
        (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
        P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) ∧
        D.card = k} := rfl

/-- For a graph property `P` and a finite simple graph `G`, `maxKeptEdges P G` is the maximum
number of edges `|E(H)|` among all spanning subgraphs `H ≤ G` satisfying `P`
(Section 2, line 96). -/
noncomputable def maxKeptEdges [Fintype V] (P : SimpleGraph V → Prop) (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
    H ≤ G ∧ P H ∧ H.edgeFinset.card = k}

theorem maxKeptEdges_def [Fintype V] (P : SimpleGraph V → Prop) (G : SimpleGraph V) :
    maxKeptEdges P G =
      sSup {k : ℕ | ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
        H ≤ G ∧ P H ∧ H.edgeFinset.card = k} := rfl

/-- Monotonicity of `minEdgeDeletion`: if `P` implies `Q`, then `minEdgeDeletion Q G ≤
minEdgeDeletion P G`, provided `P` is attainable by some deletion set `D ⊆ E(G)`. -/
theorem minEdgeDeletion_le_of_imp {P Q : SimpleGraph V → Prop} {G : SimpleGraph V}
    (himp : ∀ H : SimpleGraph V, P H → Q H)
    (hne : ∃ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V)))) :
    minEdgeDeletion Q G ≤ minEdgeDeletion P G := by
  rcases hne with ⟨D₀, hD₀sub, hPD₀⟩
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨D₀.card, D₀, hD₀sub, hPD₀, rfl⟩ ?_
  rintro k ⟨D, hDsub, hPD, rfl⟩
  exact ⟨D, hDsub, himp _ hPD, rfl⟩

/-- `minEdgeDeletion P G ≤ D.card` for any valid deletion set `D ⊆ E(G)`. -/
theorem minEdgeDeletion_le_card {P : SimpleGraph V → Prop} {G : SimpleGraph V}
    {D : Finset (Sym2 V)} (hD : (D : Set (Sym2 V)) ⊆ G.edgeSet)
    (hP : P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V)))) :
    minEdgeDeletion P G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, hP, rfl⟩

/-- If every valid deletion set has size at least `b` and some valid deletion set exists, then
`b ≤ minEdgeDeletion P G`. -/
theorem le_minEdgeDeletion {P : SimpleGraph V → Prop} {G : SimpleGraph V} {b : ℕ}
    (hne : ∃ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))))
    (hbound : ∀ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ G.edgeSet →
      P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) → b ≤ D.card) :
    b ≤ minEdgeDeletion P G := by
  rcases hne with ⟨D₀, hD₀, hP₀⟩
  refine le_csInf ⟨D₀.card, D₀, hD₀, hP₀, rfl⟩ ?_
  rintro k ⟨D, hD, hP, rfl⟩
  exact hbound D hD hP

/-- Claw-Free Edge Deletion $\CFD(G)$ (Section 1.1, line 58). -/
noncomputable def cfd (G : SimpleGraph V) : ℕ :=
  minEdgeDeletion SimpleGraph.IsClawFree G

theorem cfd_def (G : SimpleGraph V) :
    cfd G = minEdgeDeletion SimpleGraph.IsClawFree G := rfl

/-- Line Graph Edge Deletion $\LGD(G)$ (Section 1.1, line 62). -/
noncomputable def lgd (G : SimpleGraph V) : ℕ :=
  minEdgeDeletion IsLineGraph G

theorem lgd_def (G : SimpleGraph V) :
    lgd G = minEdgeDeletion IsLineGraph G := rfl

/-- Line Graph of a Forest Edge Deletion $\LFD(G)$ (Section 1.1, line 67). -/
noncomputable def lfd (G : SimpleGraph V) : ℕ :=
  minEdgeDeletion IsLineGraphOfForest G

theorem lfd_def (G : SimpleGraph V) :
    lfd G = minEdgeDeletion IsLineGraphOfForest G := rfl

/-- Claw-and-Diamond-Free Edge Deletion $\CDFD(G)$ (Section 4, Corollary 1, line 294). -/
noncomputable def cdfd (G : SimpleGraph V) : ℕ :=
  minEdgeDeletion IsClawDiamondFree G

theorem cdfd_def (G : SimpleGraph V) :
    cdfd G = minEdgeDeletion IsClawDiamondFree G := rfl

/-- $K_{1,r+1}$-Free Edge Deletion $\mathrm{SFD}_r(G)$ (Section 8, Theorem 2, line 491). -/
noncomputable def sfd (r : ℕ) (G : SimpleGraph V) : ℕ :=
  minEdgeDeletion (IsStarFree r) G

theorem sfd_def (r : ℕ) (G : SimpleGraph V) :
    sfd r G = minEdgeDeletion (IsStarFree r) G := rfl

@[simp]
theorem sfd_two_eq_cfd (G : SimpleGraph V) : sfd 2 G = cfd G := rfl

/-! ### 4. Finite Block Set, Block-Graph Clique Decomposition, and Lemma 1 -/

/-- A simple graph `G` is a **block graph** if every block of `G` is a clique. -/
def _root_.SimpleGraph.IsBlockGraph (G : SimpleGraph V) : Prop :=
  ∀ ⦃B : Set V⦄, G.IsBlock B → G.IsClique B

/-- The finite set $\blocks(G)$ of blocks of a simple graph `G` as a `Finset (Finset V)`
(Section 2, line 101). -/
noncomputable def blocksFinset [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (fun B : Finset V ↦ G.IsBlock (B : Set V))

theorem blocksFinset_def [Fintype V] (G : SimpleGraph V) :
    blocksFinset G =
      @Finset.filter (Finset V) (fun B : Finset V ↦ G.IsBlock (B : Set V))
        (Classical.decPred _) Finset.univ := rfl

@[simp]
theorem mem_blocksFinset_iff [Fintype V] {G : SimpleGraph V} {B : Finset V} :
    B ∈ blocksFinset G ↔ G.IsBlock (B : Set V) := by
  classical
  simp [blocksFinset]

/-- Equivalence between `blocksFinset G` and `G.BlockVertex`. -/
noncomputable def blocksFinsetEquivBlockVertex [Fintype V] (G : SimpleGraph V) :
    {B : Finset V // B ∈ blocksFinset G} ≃ G.BlockVertex := by
  classical
  exact {
    toFun := fun B ↦ ⟨(B.1 : Set V), mem_blocksFinset_iff.mp B.2⟩
    invFun := fun B ↦ ⟨B.1.toFinset, mem_blocksFinset_iff.mpr (by simpa using B.2)⟩
    left_inv := fun B ↦ by ext; simp
    right_inv := fun B ↦ by ext; simp
  }

/-- Every block of a block graph is a clique (Section 2, line 103). -/
theorem isClique_of_mem_blocksFinset [Fintype V] {G : SimpleGraph V} (hG : G.IsBlockGraph)
    {B : Finset V} (hB : B ∈ blocksFinset G) : G.IsClique (B : Set V) :=
  hG (mem_blocksFinset_iff.mp hB)

/-- Two distinct blocks share at most one vertex (Section 2, line 101). -/
theorem card_inter_le_one_of_mem_blocksFinset_of_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {B C : Finset V}
    (hB : B ∈ blocksFinset G) (hC : C ∈ blocksFinset G) (hBC : B ≠ C) :
    (B ∩ C).card ≤ 1 := by
  have hsub : ((B ∩ C : Finset V) : Set V).Subsingleton := by
    rw [Finset.coe_inter]
    exact (mem_blocksFinset_iff.mp hB).inter_subsingleton (mem_blocksFinset_iff.mp hC)
      fun h ↦ hBC (Finset.coe_inj.mp h)
  exact Finset.card_le_one.mpr (fun a ha b hb ↦ hsub ha hb)

/-- Every edge of `G` lies in a unique block `B ∈ blocksFinset G` (Section 2, line 101). -/
theorem existsUnique_mem_blocksFinset_of_adj [Fintype V] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) :
    ∃! B : Finset V, B ∈ blocksFinset G ∧ u ∈ B ∧ v ∈ B := by
  classical
  obtain ⟨B_set, ⟨hB_block, huv_sub⟩, hB_uniq⟩ := hadj.existsUnique_isBlock_superset_pair
  have hu : u ∈ B_set := huv_sub (Set.mem_insert u {v})
  have hv : v ∈ B_set := huv_sub (Set.mem_insert_of_mem u (Set.mem_singleton v))
  refine ⟨B_set.toFinset, ⟨mem_blocksFinset_iff.mpr (by simpa using hB_block),
    Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩, fun C ⟨hC, huC, hvC⟩ ↦ ?_⟩
  have hC_eq : (C : Set V) = B_set := hB_uniq (C : Set V) ⟨mem_blocksFinset_iff.mp hC, fun x hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact huC
    · exact (Set.mem_singleton_iff.mp hx) ▸ hvC⟩
  ext x; simp [← hC_eq]

/-- **Lemma 1 (`\label{lem1}`, Section 2, lines 177–185)**:
Let `B₁, B₂` be distinct blocks of `G` that both contain a vertex `v`, and let `u₁ ∈ B₁ \ {v}` and
`u₂ ∈ B₂ \ {v}`. Then `u₁ ≠ u₂` and `¬ G.Adj u₁ u₂`. -/
theorem not_adj_of_mem_distinct_blocks [Fintype V] {G : SimpleGraph V}
    {B₁ B₂ : Finset V} (hB₁ : B₁ ∈ blocksFinset G) (hB₂ : B₂ ∈ blocksFinset G)
    (h_distinct : B₁ ≠ B₂) {v u₁ u₂ : V} (hv₁ : v ∈ B₁) (hv₂ : v ∈ B₂)
    (hu₁ : u₁ ∈ B₁) (hu₁v : u₁ ≠ v) (hu₂ : u₂ ∈ B₂) (hu₂v : u₂ ≠ v) :
    u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
  have hB₁_block : G.IsBlock (B₁ : Set V) := mem_blocksFinset_iff.mp hB₁
  have hB₂_block : G.IsBlock (B₂ : Set V) := mem_blocksFinset_iff.mp hB₂
  have hBC' : (B₁ : Set V) ≠ (B₂ : Set V) := fun h ↦ h_distinct (Finset.coe_inj.mp h)
  have hne : u₁ ≠ u₂ := fun h_eq ↦ by
    subst h_eq
    exact hu₁v (hB₁_block.inter_subsingleton hB₂_block hBC' ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩)
  refine ⟨hne, fun hadj ↦ ?_⟩
  have hmem := hB₁_block.mem_support_of_ne hB₂_block hBC' hv₁ hv₂ hu₁ hu₂ hadj.toWalk
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact hu₁v rfl
  · exact hu₂v rfl

/-- **Lemma 1 (Indexed family form, Section 2, lines 177–185)**:
If `B : ι → Finset V` is an injective family of blocks of `G` that all contain a vertex `v`, and
`u i ∈ B i \ {v}` for each `i`, then the vertices `u i` are pairwise distinct and pairwise
nonadjacent in `G`. -/
theorem pairwise_not_adj_of_mem_distinct_blocks [Fintype V] {G : SimpleGraph V}
    {ι : Type*} {B : ι → Finset V}
    (hB : ∀ i, B i ∈ blocksFinset G) (hinj : Function.Injective B)
    {v : V} (hv : ∀ i, v ∈ B i) {u : ι → V} (hu : ∀ i, u i ∈ B i) (huv : ∀ i, u i ≠ v) :
    Function.Injective u ∧ ∀ ⦃i j : ι⦄, i ≠ j → ¬ G.Adj (u i) (u j) :=
  ⟨fun i j hij ↦ by_contra fun hne ↦ (not_adj_of_mem_distinct_blocks (hB i) (hB j) (hinj.ne hne)
      (hv i) (hv j) (hu i) (huv i) (hu j) (huv j)).1 hij,
   fun i j hne ↦ (not_adj_of_mem_distinct_blocks (hB i) (hB j) (hinj.ne hne)
      (hv i) (hv j) (hu i) (huv i) (hu j) (huv j)).2⟩

/-! ### 5. The Common Selection Problem (`\label{sec:selection}` & `\label{sec:stars}`) -/

/-- The finite set of blocks `B ∈ blocksFinset G` whose selected set `S B` contains vertex `v`. -/
noncomputable def activeBlocksOfVertex [Fintype V] (G : SimpleGraph V)
    (S : Finset V → Finset V) (v : V) : Finset (Finset V) := by
  classical exact (blocksFinset G).filter (fun B ↦ v ∈ S B)

@[simp] theorem mem_activeBlocksOfVertex_iff [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} {v : V} {B : Finset V} :
    B ∈ activeBlocksOfVertex G S v ↔ B ∈ blocksFinset G ∧ v ∈ S B := by
  classical simp [activeBlocksOfVertex]

/-- An **$r$-selection** (Section 4 Definition 1 for `r = 2`, Section 8 for general `r`) is a
family `S = (S_B)_{B ∈ \blocks}` of subsets `S B ⊆ B` such that every vertex of `G` lies in at
most `r` of the sets `S B` among `B ∈ blocksFinset G`. -/
def IsRSelection [Fintype V] (r : ℕ) (G : SimpleGraph V) (S : Finset V → Finset V) : Prop :=
  (∀ B ∈ blocksFinset G, S B ⊆ B) ∧ (∀ v : V, (activeBlocksOfVertex G S v).card ≤ r)

theorem isRSelection_def [Fintype V] (r : ℕ) (G : SimpleGraph V) (S : Finset V → Finset V) :
    IsRSelection r G S =
      ((∀ B ∈ blocksFinset G, S B ⊆ B) ∧ (∀ v : V, (activeBlocksOfVertex G S v).card ≤ r)) := rfl

@[simp] theorem isRSelection_iff [Fintype V] (r : ℕ) (G : SimpleGraph V) (S : Finset V → Finset V) :
    IsRSelection r G S ↔
      (∀ B ∈ blocksFinset G, S B ⊆ B) ∧ (∀ v : V, (activeBlocksOfVertex G S v).card ≤ r) := Iff.rfl

/-- **Definition 1 (`\label{sec:selection}`, Section 4, lines 257–259)**:
A **selection** is a family `S = (S_B)_{B ∈ \blocks}` of sets `S B ⊆ B` such that every vertex of
`G` lies in at most two of the sets `S B`. -/
def IsSelection [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) : Prop :=
  IsRSelection 2 G S

theorem isSelection_def [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :
    IsSelection G S = IsRSelection 2 G S := rfl

@[simp] theorem isSelection_iff [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :
    IsSelection G S ↔
      (∀ B ∈ blocksFinset G, S B ⊆ B) ∧ (∀ v : V, (activeBlocksOfVertex G S v).card ≤ 2) := Iff.rfl

/-- The empty family `fun _ ↦ ∅` is an $r$-selection for every `r`. -/
theorem isRSelection_empty [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    IsRSelection r G (fun _ ↦ ∅) := by
  refine ⟨fun _ _ ↦ Finset.empty_subset _, fun v ↦ ?_⟩
  have hempty : activeBlocksOfVertex G (fun _ ↦ ∅) v = ∅ := by ext B; simp
  rw [hempty, Finset.card_empty]; exact Nat.zero_le r

theorem isSelection_empty [Fintype V] (G : SimpleGraph V) : IsSelection G (fun _ ↦ ∅) :=
  isRSelection_empty 2 G

/-- The completed graph $J_S$ associated to a family `S : Finset V → Finset V` on `G`, with edge
set $\bigcup_{B \in \blocks(G)} \binom{S_B}{2}$ (Section 3, Lemma 3, line 222; Section 4,
line 261). -/
def selectionGraph [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ B ∈ blocksFinset G, u ∈ S B ∧ v ∈ S B
  symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ ↦ ⟨hne.symm, B, hB, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp] theorem selectionGraph_adj [Fintype V] {G : SimpleGraph V}
    {S : Finset V → Finset V} {u v : V} :
    (selectionGraph G S).Adj u v ↔ u ≠ v ∧ ∃ B ∈ blocksFinset G, u ∈ S B ∧ v ∈ S B := Iff.rfl

noncomputable instance instDecidableRelSelectionGraphAdj [Fintype V] (G : SimpleGraph V)
    (S : Finset V → Finset V) : DecidableRel (selectionGraph G S).Adj := by
  classical infer_instance

/-- For any family `S` with `S B ⊆ B` on a block graph `G`, `selectionGraph G S ≤ G`
(Section 3, line 203; Section 4, line 262). -/
theorem selectionGraph_le [Fintype V] {G : SimpleGraph V} (hG : G.IsBlockGraph)
    {S : Finset V → Finset V} (hsub : ∀ B ∈ blocksFinset G, S B ⊆ B) :
    selectionGraph G S ≤ G := by
  intro u v ⟨hne, B, hB, hu, hv⟩
  exact isClique_of_mem_blocksFinset hG hB (hsub B hB hu) (hsub B hB hv) hne

/-- The number of kept edges $\sum_{B \in \blocks(G)} \binom{|S_B|}{2}$ of a selection `S`
(Section 4, line 263). -/
noncomputable def selectionEdges [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) : ℕ :=
  ∑ B ∈ blocksFinset G, (S B).card.choose 2

theorem selectionEdges_def [Fintype V] (G : SimpleGraph V) (S : Finset V → Finset V) :
    selectionEdges G S = ∑ B ∈ blocksFinset G, (S B).card.choose 2 := rfl

/-- The maximum number of kept edges $\OPT_r(G)$ over all $r$-selections on `G`
(Section 4, Equation (4) for `r = 2`; Section 8 for general `r`). -/
noncomputable def optR [Fintype V] (r : ℕ) (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V → Finset V, IsRSelection r G S ∧ selectionEdges G S = k}

theorem optR_def [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    optR r G =
      sSup {k : ℕ | ∃ S : Finset V → Finset V, IsRSelection r G S ∧ selectionEdges G S = k} := rfl

/-- **Equation (4) (`\label{eqn4}`, Section 4, line 266)**:
$$\OPT(G) = \max \left\{ \sum_{B \in \blocks} \binom{|S_B|}{2} \;\middle|\;
  (S_B)_{B \in \blocks} \text{ is a selection} \right\}.$$ -/
noncomputable def opt [Fintype V] (G : SimpleGraph V) : ℕ :=
  optR 2 G

theorem opt_def [Fintype V] (G : SimpleGraph V) :
    opt G = optR 2 G := rfl

/-- The empty graph `⊥` on a vertex set `V` is the line graph of an acyclic graph (namely
the disjoint matching graph on `V × Bool` with one isolated edge per vertex of `V`). -/
theorem isLineGraphOfForest_bot : IsLineGraphOfForest (⊥ : SimpleGraph V) := by
  rw [isLineGraphOfForest_iff]
  let F : SimpleGraph (V × Bool) := {
    Adj := fun a b ↦ a.1 = b.1 ∧ a.2 ≠ b.2
    symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩
  }
  have hF_acyc : F.IsAcyclic := by
    intro a c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    rcases c with (_ | ⟨hab, _ | ⟨hbc, p⟩⟩)
    · simp at hlen
    · simp at hlen
    · rename_i b d
      have hbd : a = d := by
        ext
        · exact hab.1.trans hbc.1
        · generalize h1 : a.2 = ba
          generalize h2 : b.2 = bb
          generalize h3 : d.2 = bd
          have hne1 : ba ≠ bb := h1 ▸ h2 ▸ hab.2
          have hne2 : bb ≠ bd := h2 ▸ h3 ▸ hbc.2
          cases ba <;> cases bb <;> cases bd <;> trivial
      subst d
      have hnodup := hc.edges_nodup
      simp [Sym2.eq_swap] at hnodup
  let f : V → F.edgeSet := fun v ↦ ⟨s((v, false), (v, true)), ⟨rfl, Bool.false_ne_true⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u v huv ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have h1 : s((u, false), (u, true)) = s((v, false), (v, true)) := Subtype.ext_iff.mp huv
      have h2 : (u, false) ∈ (s((v, false), (v, true)) : Sym2 (V × Bool)) := by
        rw [← h1]
        exact Sym2.mem_mk_left _ _
      rw [Sym2.mem_iff] at h2
      rcases h2 with h2 | h2
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.fst h2
    · induction e using Sym2.ind with
      | h a b =>
        rcases a with ⟨va, ba⟩
        rcases b with ⟨vb, bb⟩
        rcases he with ⟨h1, h2⟩
        dsimp at h1 h2
        subst h1
        refine ⟨va, Subtype.ext ?_⟩
        cases ba <;> cases bb
        · exact (h2 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h2 rfl).elim
  let eqv : V ≃ F.edgeSet := Equiv.ofBijective f hbij
  refine ⟨V × Bool, F, hF_acyc, ⟨{
    toEquiv := eqv
    map_rel_iff' := by
      intro u v
      simp only [eqv, Equiv.ofBijective_apply, f, SimpleGraph.bot_adj,
        SimpleGraph.lineGraph_adj_iff_exists, iff_false, not_and, not_exists]
      intro hne w hw1 hw2
      rw [Sym2.mem_iff] at hw1 hw2
      have huw : w.1 = u := by rcases hw1 with rfl | rfl <;> rfl
      have hvw : w.1 = v := by rcases hw2 with rfl | rfl <;> rfl
      have huv : u = v := huw.symm.trans hvw
      subst huv
      exact hne rfl
  }⟩⟩

theorem isLineGraph_bot : IsLineGraph (⊥ : SimpleGraph V) :=
  isLineGraphOfForest_bot.isLineGraph

/-- Deleting all edges of `G` yields the empty graph `⊥`. -/
theorem sdiff_fromEdgeSet_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G \ SimpleGraph.fromEdgeSet (G.edgeFinset : Set (Sym2 V)) = ⊥ := by
  ext u v
  simp

/-- For any property `P` satisfied by `⊥`, a valid edge deletion set `D ⊆ E(G)` exists. -/
theorem exists_deletionSet_of_bot [Finite V] (G : SimpleGraph V)
    {P : SimpleGraph V → Prop} (hbot : P ⊥) :
    ∃ D : Finset (Sym2 V), (D : Set (Sym2 V)) ⊆ G.edgeSet ∧
      P (G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨G.edgeFinset, by simp, ?_⟩
  rw [sdiff_fromEdgeSet_edgeFinset]
  exact hbot

/-- **Equation (1) (`\label{ineq}`, Section 1.1, line 71, left inequality)**:
For every finite simple graph `G`, $\CFD(G) \le \LGD(G)$. -/
theorem cfd_le_lgd [Finite V] (G : SimpleGraph V) :
    cfd G ≤ lgd G :=
  minEdgeDeletion_le_of_imp (fun _ h ↦ h.isClawFree)
    (exists_deletionSet_of_bot G isLineGraph_bot)

/-- **Equation (1) (`\label{ineq}`, Section 1.1, line 71, right inequality)**:
For every finite simple graph `G`, $\LGD(G) \le \LFD(G)$. -/
theorem lgd_le_lfd [Finite V] (G : SimpleGraph V) :
    lgd G ≤ lfd G :=
  minEdgeDeletion_le_of_imp (fun _ h ↦ h.isLineGraph)
    (exists_deletionSet_of_bot G isLineGraphOfForest_bot)

/-- For every finite simple graph `G`, $\CFD(G) \le \CDFD(G)$
(Section 4, proof of Corollary 1, line 302). -/
theorem cfd_le_cdfd [Finite V] (G : SimpleGraph V) :
    cfd G ≤ cdfd G :=
  minEdgeDeletion_le_of_imp (fun _ h ↦ h.isClawFree)
    (exists_deletionSet_of_bot G isClawDiamondFree_bot)

/-- For every finite simple graph `G`, $\CDFD(G) \le \LFD(G)$
(Section 4, proof of Corollary 1, line 304). -/
theorem cdfd_le_lfd [Finite V] (G : SimpleGraph V) : cdfd G ≤ lfd G :=
  minEdgeDeletion_le_of_imp (fun _ h ↦ h.isClawDiamondFree)
    (exists_deletionSet_of_bot G isLineGraphOfForest_bot)

/-- For any spanning subgraph `H ≤ G`, the deleted edge set `D = G.edgeFinset \ H.edgeFinset`
satisfies `G \ fromEdgeSet D = H` and `D.card = G.edgeFinset.card - H.edgeFinset.card`
(Section 2, lines 93–98). -/
theorem sdiff_fromEdgeSet_sdiff_edgeFinset [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) :
    G \ SimpleGraph.fromEdgeSet ((G.edgeFinset \ H.edgeFinset : Finset (Sym2 V)) : Set (Sym2 V)) =
      H ∧
    (G.edgeFinset \ H.edgeFinset).card = G.edgeFinset.card - H.edgeFinset.card := by
  refine ⟨?_, Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono hHG)⟩
  ext u v
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, Finset.mem_sdiff,
    SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun ⟨hG, hnot⟩ ↦ by by_contra hH; exact hnot ⟨⟨hG, hH⟩, hG.ne⟩,
    fun hH ↦ ⟨hHG hH, fun ⟨⟨_, hnotH⟩, _⟩ ↦ hnotH hH⟩⟩

/-- If `H ≤ G` is a spanning subgraph satisfying `P H`, then
`minEdgeDeletion P G ≤ G.edgeFinset.card - H.edgeFinset.card` (Section 2, line 96). -/
theorem minEdgeDeletion_le_card_edgeFinset_sub [Fintype V]
    {P : SimpleGraph V → Prop} {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hPH : P H) :
    minEdgeDeletion P G ≤ G.edgeFinset.card - H.edgeFinset.card := by
  classical
  have ⟨heq, hcard⟩ := sdiff_fromEdgeSet_sdiff_edgeFinset hHG
  rw [← hcard]
  refine minEdgeDeletion_le_card (fun e he ↦ ?_) (by rw [heq]; exact hPH)
  rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he; exact he.1

/-- Conversely, for any deletion set `D`, the spanning subgraph `H = G \ fromEdgeSet D` satisfies
`H.edgeSet = G.edgeSet \ D`. -/
theorem edgeSet_sdiff_fromEdgeSet {G : SimpleGraph V} {D : Set (Sym2 V)} :
    (G \ SimpleGraph.fromEdgeSet D).edgeSet = G.edgeSet \ D := by
  ext e; induction e using Sym2.ind with | h u v =>
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj,
    Set.mem_sdiff, not_and]
  exact ⟨fun ⟨hG, hnot⟩ ↦ ⟨hG, fun hmem ↦ hnot hmem hG.ne⟩,
    fun ⟨hG, hnot⟩ ↦ ⟨hG, fun hmem _ ↦ hnot hmem⟩⟩

/-- Every spanning subgraph `H ≤ G` satisfying `P H` has at most `maxKeptEdges P G` edges. -/
theorem le_maxKeptEdges [Fintype V] {P : SimpleGraph V → Prop} {G H : SimpleGraph V}
    [DecidableRel H.Adj] (hHG : H ≤ G) (hPH : P H) :
    H.edgeFinset.card ≤ maxKeptEdges P G := by
  classical
  refine le_csSup ⟨G.edgeFinset.card, ?_⟩ ⟨H, inferInstance, hHG, hPH, rfl⟩
  rintro k ⟨H', _, hH'G, _, rfl⟩
  exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hH'G)

/-- If `P ⊥`, there exists a spanning subgraph `H ≤ G` satisfying `P H` that attains
`maxKeptEdges P G` (Section 2, line 96). -/
theorem exists_le_and_card_edgeFinset_eq_maxKeptEdges [Fintype V]
    {P : SimpleGraph V → Prop} (G : SimpleGraph V) (hbot : P ⊥) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ P H ∧ H.edgeFinset.card = maxKeptEdges P G := by
  classical
  have hne : {k : ℕ | ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ P H ∧ H.edgeFinset.card = k}.Nonempty :=
    ⟨0, ⊥, inferInstance, bot_le, hbot, by simp⟩
  have hbdd : BddAbove {k : ℕ | ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ P H ∧ H.edgeFinset.card = k} := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro k ⟨H', _, hH'G, _, rfl⟩
    exact Finset.card_le_card (SimpleGraph.edgeFinset_mono hH'G)
  exact Nat.sSup_mem hne hbdd

/-- **Kept-Edge Dual Equation (Section 2, lines 95–98)**:
For any graph property `P` satisfied by `⊥` and any finite graph `G` with $m = |E(G)|$,
$$\text{minEdgeDeletion}(P, G) = m - \max\{\,|E(H)| : H \le G,\; P(H)\,\}.$$ -/
theorem minEdgeDeletion_eq_card_edgeFinset_sub_maxKeptEdges [Fintype V]
    {P : SimpleGraph V → Prop} (G : SimpleGraph V) [DecidableRel G.Adj] (hbot : P ⊥) :
    minEdgeDeletion P G = G.edgeFinset.card - maxKeptEdges P G := by
  classical
  apply le_antisymm
  · obtain ⟨H, _, hHG, hPH, hcard⟩ := exists_le_and_card_edgeFinset_eq_maxKeptEdges G hbot
    rw [← hcard]; exact minEdgeDeletion_le_card_edgeFinset_sub hHG hPH
  · refine le_minEdgeDeletion (exists_deletionSet_of_bot G hbot) fun D hD hPH ↦ ?_
    let H := G \ SimpleGraph.fromEdgeSet (D : Set (Sym2 V))
    have hD_sub : D ⊆ G.edgeFinset := fun _ he ↦ SimpleGraph.mem_edgeFinset.mpr (hD he)
    have hH_edges : H.edgeFinset = G.edgeFinset \ D := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, H, edgeSet_sdiff_fromEdgeSet,
        Finset.mem_sdiff, Set.mem_sdiff, Finset.mem_coe]
    have hcard_H : G.edgeFinset.card - D.card ≤ maxKeptEdges P G := by
      rw [← Finset.card_sdiff_of_subset hD_sub, ← hH_edges]
      convert le_maxKeptEdges (H := H) sdiff_le hPH
    have hD_le : D.card ≤ G.edgeFinset.card := Finset.card_le_card hD_sub
    omega

/-- **Claw-Free Kept-Edge Dual Equation (Section 2, line 96)**:
$$\CFD(G) = m - \max\{\,|E(H)| : H \text{ is a claw-free spanning subgraph of } G\,\}.$$ -/
theorem cfd_eq_card_edgeFinset_sub_maxKeptEdges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    cfd G = G.edgeFinset.card - maxKeptEdges SimpleGraph.IsClawFree G :=
  minEdgeDeletion_eq_card_edgeFinset_sub_maxKeptEdges G isClawFree_bot

/-- **Line-Graph Kept-Edge Dual Equation (Section 2, line 98)**:
$$\LGD(G) = m - \max\{\,|E(H)| : H \text{ is a line-graph spanning subgraph of } G\,\}.$$ -/
theorem lgd_eq_card_edgeFinset_sub_maxKeptEdges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lgd G = G.edgeFinset.card - maxKeptEdges IsLineGraph G :=
  minEdgeDeletion_eq_card_edgeFinset_sub_maxKeptEdges G isLineGraph_bot

/-- **Forest-Line-Graph Kept-Edge Dual Equation (Section 2, line 98)**:
$$\LFD(G) = m - \max\{\,|E(H)| : H \text{ is a forest-line-graph spanning subgraph of } G\,\}.$$ -/
theorem lfd_eq_card_edgeFinset_sub_maxKeptEdges [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lfd G = G.edgeFinset.card - maxKeptEdges IsLineGraphOfForest G :=
  minEdgeDeletion_eq_card_edgeFinset_sub_maxKeptEdges G isLineGraphOfForest_bot

end Papers.arxiv_2610_20510
