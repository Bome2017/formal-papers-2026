module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming
public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Biclique Decompositions from Welzl Orders

Foundational definitions and basic API for the formalization of
Jean Cardinal, Rose McCarty, and Yelena Yuditsky,
*Biclique decompositions from Welzl orders* (`arXiv:2606.09785`):

- **Bicliques, biclique covers, and biclique decompositions** (`Biclique`, `IsBicliqueCover`,
  `IsBicliqueDecomposition`, `bicliqueCoverSize`, `bicliqueVertexCount`), bridged to
  `PaperLib.Combinatorics.Hypergraph.CompletePartiteCover` (`SimpleGraph.IsBicliquePartition`).
- **Open neighborhood complexity** (`openNeighborhoodTrace`, `openNeighborhoodComplexityOn`,
  `openNeighborhoodComplexity`), matching `η_G(m)` in `main.tex:205-208, 277`.
- **Interval count, breakpoints, contiguity, and total contiguity** (`IsIntervalInFin`,
  `intervalCount`, `breakpointCount`, `contiguity`, `totalContiguity`).
- **Neighborhood Hamming weight of spanning trees** (`neighborhoodHammingDist`,
  `spanningTreeHammingWeight`, `minSpanningTreeHammingWeight`).
-/

public section

namespace Papers.arxiv_2606_09785

open Finset

/-! ### 1. Bicliques, Biclique Covers, and Biclique Decompositions -/

section Bicliques

variable {V : Type*}

/-- A **biclique** (complete bipartite subgraph) of a simple graph `G`, specified by two disjoint
finite vertex subsets `left` and `right` such that every vertex in `left` is adjacent in `G` to
every vertex in `right`. -/
@[ext]
structure Biclique (G : SimpleGraph V) where
  /-- Left part of the biclique. -/
  left : Finset V
  /-- Right part of the biclique. -/
  right : Finset V
  /-- The two parts are disjoint. -/
  disjoint : Disjoint left right
  /-- Every vertex in `left` is adjacent in `G` to every vertex in `right`. -/
  adj : ∀ u ∈ left, ∀ v ∈ right, G.Adj u v

/-- The vertex set `left ∪ right` of a biclique. -/
def Biclique.vertices [DecidableEq V] {G : SimpleGraph V} (B : Biclique G) : Finset V :=
  B.left ∪ B.right

/-- The vertex-size `|V(B)| = |left| + |right|` of a biclique. -/
def Biclique.size {G : SimpleGraph V} (B : Biclique G) : ℕ :=
  B.left.card + B.right.card

/-- Membership in a biclique's vertex set. -/
@[simp]
theorem Biclique.mem_vertices [DecidableEq V] {G : SimpleGraph V} (B : Biclique G) (v : V) :
    v ∈ B.vertices ↔ v ∈ B.left ∨ v ∈ B.right := by
  exact Finset.mem_union

/-- The cardinality of `B.vertices` equals `B.size`. -/
@[simp]
theorem Biclique.card_vertices [DecidableEq V] {G : SimpleGraph V} (B : Biclique G) :
    B.vertices.card = B.size := by
  rw [Biclique.vertices, Biclique.size, Finset.card_union_of_disjoint B.disjoint]

/-- Whether a biclique `B` contains the undirected pair `{u, v}` as one of its edges. -/
def Biclique.CoversEdge {G : SimpleGraph V} (B : Biclique G) (u v : V) : Prop :=
  (u ∈ B.left ∧ v ∈ B.right) ∨ (v ∈ B.left ∧ u ∈ B.right)

/-- Characterization of `Biclique.CoversEdge`. -/
theorem Biclique.coversEdge_iff {G : SimpleGraph V} (B : Biclique G) (u v : V) :
    B.CoversEdge u v ↔ (u ∈ B.left ∧ v ∈ B.right) ∨ (v ∈ B.left ∧ u ∈ B.right) := by
  rfl

/-- `Biclique.CoversEdge` is decidable when vertex equality is decidable. -/
instance Biclique.instDecidableCoversEdge [DecidableEq V] {G : SimpleGraph V}
    (B : Biclique G) (u v : V) : Decidable (B.CoversEdge u v) :=
  inferInstanceAs (Decidable ((u ∈ B.left ∧ v ∈ B.right) ∨ (v ∈ B.left ∧ u ∈ B.right)))

/-- Symmetry of `Biclique.CoversEdge`. -/
theorem Biclique.coversEdge_symm {G : SimpleGraph V} {B : Biclique G} {u v : V}
    (h : B.CoversEdge u v) : B.CoversEdge v u :=
  h.symm

/-- Every edge covered by a biclique of `G` is an edge of `G`. -/
theorem Biclique.adj_of_coversEdge {G : SimpleGraph V} {B : Biclique G} {u v : V}
    (h : B.CoversEdge u v) : G.Adj u v := by
  rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact B.adj u hu v hv
  · exact (B.adj v hv u hu).symm

/-- The total **size** `∑_{B ∈ ℬ} |V(B)|` of a list of bicliques (`main.tex:96`). -/
def bicliqueCoverSize {G : SimpleGraph V} (ℬ : List (Biclique G)) : ℕ :=
  (ℬ.map Biclique.size).sum

/-- Empty collection of bicliques has size `0`. -/
@[simp]
theorem bicliqueCoverSize_nil {G : SimpleGraph V} :
    bicliqueCoverSize ([] : List (Biclique G)) = 0 := by
  rfl

/-- Size of `B :: ℬ`. -/
@[simp]
theorem bicliqueCoverSize_cons {G : SimpleGraph V} (B : Biclique G) (ℬ : List (Biclique G)) :
    bicliqueCoverSize (B :: ℬ) = B.size + bicliqueCoverSize ℬ := by
  rfl

/-- Size is additive under list concatenation. -/
@[simp]
theorem bicliqueCoverSize_append {G : SimpleGraph V} (ℬ₁ ℬ₂ : List (Biclique G)) :
    bicliqueCoverSize (ℬ₁ ++ ℬ₂) = bicliqueCoverSize ℬ₁ + bicliqueCoverSize ℬ₂ := by
  simp [bicliqueCoverSize]

/-- The number of bicliques in `ℬ` containing vertex `v`. -/
def bicliqueVertexCount [DecidableEq V] {G : SimpleGraph V} (ℬ : List (Biclique G)) (v : V) : ℕ :=
  ℬ.countP (fun B ↦ decide (v ∈ B.left ∨ v ∈ B.right))

/-- Explicit `countP` formula for `bicliqueVertexCount`. -/
theorem bicliqueVertexCount_eq [DecidableEq V] {G : SimpleGraph V} (ℬ : List (Biclique G))
    (v : V) :
    bicliqueVertexCount ℬ v = ℬ.countP (fun B ↦ decide (v ∈ B.left ∨ v ∈ B.right)) := by
  rfl

/-- Equivalently, the size of a biclique collection equals the sum over all vertices of the number
of bicliques containing that vertex (`main.tex:96`). -/
theorem bicliqueCoverSize_eq_sum_vertexCount [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ℬ : List (Biclique G)) :
    bicliqueCoverSize ℬ = ∑ v : V, bicliqueVertexCount ℬ v := by
  induction ℬ with
  | nil => simp [bicliqueCoverSize, bicliqueVertexCount]
  | cons B rest ih =>
    rw [bicliqueCoverSize_cons, ih]
    have hstep : ∀ v : V, bicliqueVertexCount (B :: rest) v =
        (if v ∈ B.left ∨ v ∈ B.right then 1 else 0) + bicliqueVertexCount rest v := fun v ↦ by
      simp only [bicliqueVertexCount, List.countP_cons]
      by_cases hv : v ∈ B.left ∨ v ∈ B.right <;> simp [hv, Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [← B.card_vertices]
    have hfilt : B.vertices = Finset.univ.filter (fun v : V ↦ v ∈ B.left ∨ v ∈ B.right) := by
      ext v; simp [Biclique.mem_vertices]
    rw [hfilt, Finset.card_filter]

/-- If every vertex belongs to at most `k` bicliques of `ℬ`, then `bicliqueCoverSize ℬ ≤ |V| * k`
(`main.tex:284`). -/
theorem bicliqueCoverSize_le_of_vertexCount_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {ℬ : List (Biclique G)} {k : ℕ} (h : ∀ v : V, bicliqueVertexCount ℬ v ≤ k) :
    bicliqueCoverSize ℬ ≤ Fintype.card V * k := by
  rw [bicliqueCoverSize_eq_sum_vertexCount]
  calc ∑ v : V, bicliqueVertexCount ℬ v
      ≤ ∑ _v : V, k := Finset.sum_le_sum fun v _ ↦ h v
    _ = Fintype.card V * k := by simp

/-- A **biclique cover** of `G` is a list of bicliques of `G` such that every edge of `G` is
covered by at least one biclique (`main.tex:95`). -/
def IsBicliqueCover {G : SimpleGraph V} (ℬ : List (Biclique G)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ∃ B ∈ ℬ, B.CoversEdge u v

/-- Characterization of `IsBicliqueCover`. -/
theorem isBicliqueCover_iff {G : SimpleGraph V} (ℬ : List (Biclique G)) :
    IsBicliqueCover ℬ ↔ ∀ ⦃u v : V⦄, G.Adj u v → ∃ B ∈ ℬ, B.CoversEdge u v := by
  rfl

/-- A **biclique decomposition** of `G` is a list of bicliques of `G` such that every edge of `G`
is covered by a unique biclique index (`main.tex:95`). -/
def IsBicliqueDecomposition [DecidableEq V] {G : SimpleGraph V} (ℬ : List (Biclique G)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → ℬ.countP (fun B ↦ decide (B.CoversEdge u v)) = 1

/-- Characterization of `IsBicliqueDecomposition`. -/
theorem isBicliqueDecomposition_iff [DecidableEq V] {G : SimpleGraph V} (ℬ : List (Biclique G)) :
    IsBicliqueDecomposition ℬ ↔
      ∀ ⦃u v : V⦄, G.Adj u v → ℬ.countP (fun B ↦ decide (B.CoversEdge u v)) = 1 := by
  rfl

/-- Every biclique decomposition is a biclique cover. -/
theorem IsBicliqueDecomposition.isBicliqueCover [DecidableEq V] {G : SimpleGraph V}
    {ℬ : List (Biclique G)} (h : IsBicliqueDecomposition ℬ) : IsBicliqueCover ℬ := by
  intro u v huv
  have hpos : 0 < ℬ.countP (fun B ↦ decide (B.CoversEdge u v)) := by rw [h huv]; exact Nat.one_pos
  obtain ⟨B, hB, hcov⟩ := List.countP_pos_iff.mp hpos
  exact ⟨B, hB, of_decide_eq_true hcov⟩

private lemma card_filter_fin_getElem {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length ↦ p l[i] = true).card = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, Finset.card_filter]
    change ∑ i : Fin (rest.length + 1), (if p (a :: rest)[i] = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    have hrest : ∑ i : Fin rest.length, (if p rest[i] = true then 1 else 0) =
        (rest.filter p).length := by
      rw [← Finset.card_filter]; exact ih
    change (if p a = true then 1 else 0) +
      ∑ i : Fin rest.length, (if p rest[i] = true then 1 else 0) = _
    rw [hrest]
    cases p a <;> simp [Nat.add_comm]

/-- Bridge to `PaperLib`'s `SimpleGraph.IsBicliquePartition`: a list biclique decomposition
`ℬ` gives a `SimpleGraph.IsBicliquePartition` indexed by `Fin ℬ.length`. -/
theorem IsBicliqueDecomposition.to_isBicliquePartition [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ℬ : List (Biclique G)} (h : IsBicliqueDecomposition ℬ) :
    SimpleGraph.IsBicliquePartition (Finset.univ : Finset (Fin ℬ.length))
      (fun i ↦ (ℬ[i]).left) (fun i ↦ (ℬ[i]).right) G := by
  refine ⟨fun i _ ↦ (ℬ[i]).disjoint, fun u v _ ↦ ?_⟩
  have hcount :
      #{i : Fin ℬ.length | (u ∈ (ℬ[i]).left ∧ v ∈ (ℬ[i]).right) ∨
        (v ∈ (ℬ[i]).left ∧ u ∈ (ℬ[i]).right)} =
      ℬ.countP (fun B ↦ decide (B.CoversEdge u v)) := by
    rw [List.countP_eq_length_filter,
      ← card_filter_fin_getElem ℬ (fun B ↦ decide (B.CoversEdge u v))]
    congr 1
  rw [hcount]
  split_ifs with huv
  · exact h huv
  · rw [List.countP_eq_zero]
    intro B _ hcov
    exact huv (B.adj_of_coversEdge (of_decide_eq_true hcov))

/-- Restricting a biclique of `G` by a vertex predicate `p`. -/
def Biclique.filter {G : SimpleGraph V} (B : Biclique G) (p : V → Prop)
    [DecidablePred p] : Biclique G where
  left := B.left.filter p
  right := B.right.filter p
  disjoint := B.disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  adj u hu v hv := B.adj u (Finset.mem_of_mem_filter u hu) v (Finset.mem_of_mem_filter v hv)

/-- Filtering a biclique does not increase its size. -/
theorem Biclique.size_filter_le {G : SimpleGraph V} (B : Biclique G)
    (p : V → Prop) [DecidablePred p] : (B.filter p).size ≤ B.size :=
  Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)

/-- Transporting a biclique along a graph isomorphism `e : G ≃g H`. -/
def Biclique.mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (B : Biclique G) (e : G ≃g H) : Biclique H where
  left := B.left.map e.toEquiv.toEmbedding
  right := B.right.map e.toEquiv.toEmbedding
  disjoint := (Finset.disjoint_map e.toEquiv.toEmbedding).mpr B.disjoint
  adj x hx y hy := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact e.map_rel_iff.mpr (B.adj u hu v hv)

/-- Transporting a biclique preserves its size. -/
@[simp]
theorem Biclique.size_mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (B : Biclique G) (e : G ≃g H) : (B.mapIso e).size = B.size := by
  simp [Biclique.size, Biclique.mapIso]

/-- Transporting a biclique preserves edge coverage. -/
theorem Biclique.coversEdge_mapIso_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (B : Biclique G) (e : G ≃g H) (u v : V) :
    (B.mapIso e).CoversEdge (e u) (e v) ↔ B.CoversEdge u v := by
  simp only [Biclique.CoversEdge, Biclique.mapIso, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, e.injective.eq_iff, exists_eq_right]

/-- Transporting a biclique decomposition along a graph isomorphism preserves the decomposition. -/
theorem IsBicliqueDecomposition.mapIso {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {ℬ : List (Biclique G)}
    (h : IsBicliqueDecomposition ℬ) (e : G ≃g H) :
    IsBicliqueDecomposition (ℬ.map (fun B ↦ B.mapIso e)) := by
  intro x y hxy
  rw [List.countP_map]
  have huv : G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.mpr hxy
  have hfun : (fun B : Biclique G ↦ decide ((B.mapIso e).CoversEdge x y)) =
      (fun B : Biclique G ↦ decide (B.CoversEdge (e.symm x) (e.symm y))) := by
    funext B
    have hiff : (B.mapIso e).CoversEdge x y ↔ B.CoversEdge (e.symm x) (e.symm y) := by
      simpa using B.coversEdge_mapIso_iff e (e.symm x) (e.symm y)
    exact decide_eq_decide.mpr hiff
  change ℬ.countP (fun B ↦ decide ((B.mapIso e).CoversEdge x y)) = 1
  rw [hfun]
  exact h huv

/-- Transporting a biclique cover along a graph isomorphism preserves cover size. -/
@[simp]
theorem bicliqueCoverSize_mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ℬ : List (Biclique G)) (e : G ≃g H) :
    bicliqueCoverSize (ℬ.map (fun B ↦ B.mapIso e)) = bicliqueCoverSize ℬ := by
  simp [bicliqueCoverSize, List.map_map, Function.comp_def]

/-- Transporting a biclique list preserves per-vertex biclique counts. -/
theorem bicliqueVertexCount_mapIso {W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (ℬ : List (Biclique G)) (e : G ≃g H) (v : V) :
    bicliqueVertexCount (ℬ.map (fun B ↦ B.mapIso e)) (e v) = bicliqueVertexCount ℬ v := by
  simp only [bicliqueVertexCount, List.countP_map]
  congr 1
  funext B
  simp only [Function.comp_apply, Biclique.mapIso, Finset.mem_map, Equiv.coe_toEmbedding,
    RelIso.coe_fn_toEquiv, e.injective.eq_iff, exists_eq_right]

/-- Lifting a biclique from a subgraph `G ≤ H` to `H`. -/
def Biclique.ofLe {G H : SimpleGraph V} (B : Biclique G) (hGH : G ≤ H) : Biclique H where
  left := B.left
  right := B.right
  disjoint := B.disjoint
  adj u hu v hv := hGH (B.adj u hu v hv)

/-- Empty biclique decomposition for the edgeless graph `⊥`. -/
theorem isBicliqueDecomposition_nil_bot [DecidableEq V] :
    IsBicliqueDecomposition ([] : List (Biclique (⊥ : SimpleGraph V))) := by
  intro u v huv
  exact False.elim huv

end Bicliques

/-! ### 2. Open Neighborhood Complexity -/

section OpenNeighborhoodComplexity

variable {V W : Type*}

/-- The **open-neighborhood trace** of `G` on a vertex subset `C : Finset V`:
`{N(v) ∩ C : v ∈ V(G)}` (`main.tex:207, 277`, where a vertex is not in its own neighborhood). -/
noncomputable def openNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    Finset (Finset V) := by
  classical exact Finset.univ.image fun v : V ↦ C.filter (fun u ↦ G.Adj v u)

/-- Membership characterization for `openNeighborhoodTrace`. -/
theorem mem_openNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (C T : Finset V) :
    T ∈ openNeighborhoodTrace G C ↔
      ∃ v : V, ∀ u : V, u ∈ T ↔ u ∈ C ∧ G.Adj v u := by
  classical
  simp only [openNeighborhoodTrace, Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun v ↦ ?_
  constructor
  · rintro rfl u; simp
  · intro h; ext u; simpa using (h u).symm

/-- The number of distinct open neighborhoods inside `C`: `|{N(v) ∩ C : v ∈ V(G)}|`. -/
noncomputable def openNeighborhoodComplexityOn [Fintype V] (G : SimpleGraph V) (C : Finset V) : ℕ :=
  (openNeighborhoodTrace G C).card

/-- Characterization of `openNeighborhoodComplexityOn` as the cardinality of the trace. -/
theorem openNeighborhoodComplexityOn_eq_card_trace [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    openNeighborhoodComplexityOn G C = (openNeighborhoodTrace G C).card := by
  rfl

/-- The **open neighborhood complexity** `η_G(m)` of a finite graph `G`:
`η_G(m) = max_{C ⊆ V(G), |C| = m} |{N(v) ∩ C : v ∈ V(G)}|` (`main.tex:207`). -/
noncomputable def openNeighborhoodComplexity [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ :=
  (Finset.univ.powersetCard m).sup (openNeighborhoodComplexityOn G)

/-- For any `C : Finset V`, `openNeighborhoodComplexityOn G C ≤ openNeighborhoodComplexity G #C`. -/
theorem openNeighborhoodComplexityOn_le [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    openNeighborhoodComplexityOn G C ≤ openNeighborhoodComplexity G C.card :=
  Finset.le_sup (f := openNeighborhoodComplexityOn G)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, rfl⟩)

/-- `openNeighborhoodComplexity G m ≤ k` iff every `m`-element subset `C` has trace size `≤ k`. -/
theorem openNeighborhoodComplexity_le_iff [Fintype V] (G : SimpleGraph V) (m k : ℕ) :
    openNeighborhoodComplexity G m ≤ k ↔
      ∀ C : Finset V, C.card = m → openNeighborhoodComplexityOn G C ≤ k := by
  rw [openNeighborhoodComplexity, Finset.sup_le_iff]
  refine ⟨fun h C hC ↦ h C (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, hC⟩),
    fun h C hC ↦ h C (Finset.mem_powersetCard.mp hC).2⟩

/-- The open neighborhood complexity on `C` is at most `2 ^ C.card`. -/
theorem openNeighborhoodComplexityOn_le_two_pow [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    openNeighborhoodComplexityOn G C ≤ 2 ^ C.card := by
  classical
  have hsub : openNeighborhoodTrace G C ⊆ C.powerset := by
    intro T hT
    rw [Finset.mem_powerset]
    obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C T).mp hT
    intro u hu
    exact ((hv u).mp hu).1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_powerset C)

/-- The open neighborhood complexity on `C` is at most `|V|`. -/
theorem openNeighborhoodComplexityOn_le_card [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    openNeighborhoodComplexityOn G C ≤ Fintype.card V := by
  classical
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- Isomorphic graphs have equal open neighborhood complexity on mapped subsets. -/
theorem openNeighborhoodComplexityOn_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (C : Finset V) :
    openNeighborhoodComplexityOn G C =
      openNeighborhoodComplexityOn H (C.map e.toEquiv.toEmbedding) := by
  classical
  refine Finset.card_bij (fun T _ ↦ T.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro T hT
    obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace G C T).mp hT
    refine (mem_openNeighborhoodTrace H _ _).mpr ⟨e v, fun y ↦ ?_⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := (hv x).mp hx
      exact ⟨⟨x, hx'.1, rfl⟩, e.map_rel_iff.mpr hx'.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hadj⟩
      exact ⟨x, (hv x).mpr ⟨hx, e.map_rel_iff.mp hadj⟩, rfl⟩
  · intro T₁ _ T₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro T' hT'
    obtain ⟨w, hw⟩ := (mem_openNeighborhoodTrace H _ T').mp hT'
    let T : Finset V := C.filter (fun u ↦ G.Adj (e.symm w) u)
    refine ⟨T, (mem_openNeighborhoodTrace G C T).mpr ⟨e.symm w, fun u ↦ by simp [T]⟩, ?_⟩
    ext y
    simp only [T, Finset.mem_map, Finset.mem_filter, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    rw [hw y]
    constructor
    · rintro ⟨x, ⟨hxC, hadj⟩, rfl⟩
      refine ⟨Finset.mem_map.mpr ⟨x, hxC, rfl⟩, ?_⟩
      simpa using e.map_rel_iff.mpr hadj
    · rintro ⟨hyC, hadj⟩
      obtain ⟨x, hxC, rfl⟩ := Finset.mem_map.mp hyC
      refine ⟨x, ⟨hxC, ?_⟩, rfl⟩
      simpa using e.symm.map_rel_iff.mpr hadj

/-- Isomorphic graphs have equal open neighborhood complexity `η_G(m) = η_H(m)`. -/
theorem openNeighborhoodComplexity_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (m : ℕ) :
    openNeighborhoodComplexity G m = openNeighborhoodComplexity H m := by
  refine le_antisymm ?_ ?_
  · rw [openNeighborhoodComplexity_le_iff]
    intro C hC
    rw [openNeighborhoodComplexityOn_iso e C]
    have hcard : (C.map e.toEquiv.toEmbedding).card = m := by simpa using hC
    exact hcard ▸ openNeighborhoodComplexityOn_le H (C.map e.toEquiv.toEmbedding)
  · rw [openNeighborhoodComplexity_le_iff]
    intro C hC
    rw [openNeighborhoodComplexityOn_iso e.symm C]
    have hcard : (C.map e.symm.toEquiv.toEmbedding).card = m := by simpa using hC
    exact hcard ▸ openNeighborhoodComplexityOn_le G (C.map e.symm.toEquiv.toEmbedding)

/-- Open neighborhood complexity is monotone under induced subgraphs. -/
theorem openNeighborhoodComplexity_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] (m : ℕ) :
    openNeighborhoodComplexity (G.induce S) m ≤ openNeighborhoodComplexity G m := by
  classical
  rw [openNeighborhoodComplexity_le_iff]
  intro C hC
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C' : Finset V := C.map emb
  have hC' : C'.card = m := by simpa [C'] using hC
  have hle : openNeighborhoodComplexityOn (G.induce S) C ≤ openNeighborhoodComplexityOn G C' := by
    refine Finset.card_le_card_of_injOn (fun T ↦ T.map emb) ?_ ?_
    · intro T hT
      rw [Finset.mem_coe] at hT ⊢
      obtain ⟨v, hv⟩ := (mem_openNeighborhoodTrace (G.induce S) C T).mp hT
      refine (mem_openNeighborhoodTrace G C' (T.map emb)).mpr ⟨v.1, fun u ↦ ?_⟩
      simp only [C', Finset.mem_map, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' := (hv x).mp hx
        exact ⟨⟨x, hx'.1, rfl⟩, hx'.2⟩
      · rintro ⟨⟨x, hx, rfl⟩, hadj⟩
        exact ⟨x, (hv x).mpr ⟨hx, hadj⟩, rfl⟩
    · intro T₁ _ T₂ _ hEq
      exact Finset.map_injective emb hEq
  exact hle.trans (hC' ▸ openNeighborhoodComplexityOn_le G C')

/-- A graph `G` has **polynomial neighborhood complexity** with parameters `(c, d)` if
`η_G(m) ≤ c * m ^ d` for all `1 ≤ m ≤ |V|` (`main.tex:217, 387`). -/
def HasPolyNeighborhoodComplexity [Fintype V] (G : SimpleGraph V) (c d : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card V → (openNeighborhoodComplexity G m : ℝ) ≤ c * (m : ℝ) ^ d

/-- Characterization of `HasPolyNeighborhoodComplexity`. -/
theorem hasPolyNeighborhoodComplexity_iff [Fintype V] (G : SimpleGraph V) (c d : ℝ) :
    HasPolyNeighborhoodComplexity G c d ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card V →
        (openNeighborhoodComplexity G m : ℝ) ≤ c * (m : ℝ) ^ d := by
  rfl

/-- A graph `G` has **linear neighborhood complexity** with constant `c` if `η_G(m) ≤ c * m` for
all `1 ≤ m ≤ |V|` (`main.tex:218, 395`). -/
def HasLinearNeighborhoodComplexity [Fintype V] (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card V → (openNeighborhoodComplexity G m : ℝ) ≤ c * (m : ℝ)

/-- Characterization of `HasLinearNeighborhoodComplexity`. -/
theorem hasLinearNeighborhoodComplexity_iff [Fintype V] (G : SimpleGraph V) (c : ℝ) :
    HasLinearNeighborhoodComplexity G c ↔
      ∀ m : ℕ, 1 ≤ m → m ≤ Fintype.card V → (openNeighborhoodComplexity G m : ℝ) ≤ c * (m : ℝ) := by
  rfl

/-- Linear neighborhood complexity is the `d = 1` case of polynomial neighborhood complexity. -/
theorem hasLinearNeighborhoodComplexity_iff_poly_one [Fintype V] (G : SimpleGraph V) (c : ℝ) :
    HasLinearNeighborhoodComplexity G c ↔ HasPolyNeighborhoodComplexity G c 1 := by
  simp [HasLinearNeighborhoodComplexity, HasPolyNeighborhoodComplexity]

end OpenNeighborhoodComplexity

/-! ### 3. Interval Count, Breakpoints, Contiguity, and Total Contiguity -/

section IntervalAndBreakpoints

variable {V W : Type*}

/-- The number of **runs** (inclusion-wise maximal intervals) of a predicate `P : Fin n → Prop`:
equivalently, the number of positions `i : Fin n` where `P i` holds and either `i = 0` or
`¬ P (i - 1)`. -/
noncomputable def finIntervalCount {n : ℕ} (P : Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦
    P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩).card

/-- Filter-cardinality formula for `finIntervalCount`. -/
theorem finIntervalCount_eq_card_filter {n : ℕ} (P : Fin n → Prop)
    [inst : DecidablePred fun i : Fin n ↦ P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩] :
    finIntervalCount P = (@Finset.filter (Fin n) _ inst Finset.univ).card := by
  simp only [finIntervalCount]
  congr 1
  ext i
  simp

/-- The number of **breakpoints** (adjacent transitions `01` or `10`) of a predicate
`P : Fin n → Prop`: positions `t : Fin (n - 1)` where `P t ↔ ¬ P (t + 1)` (`main.tex:417`). -/
noncomputable def finBreakpointCount {n : ℕ} (P : Fin n → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin (n - 1) ↦
    P ⟨t.1, by omega⟩ ↔ ¬ P ⟨t.1 + 1, by omega⟩).card

/-- Filter-cardinality formula for `finBreakpointCount`. -/
theorem finBreakpointCount_eq_card_filter {n : ℕ} (P : Fin n → Prop)
    [inst : DecidablePred fun t : Fin (n - 1) ↦ P ⟨t.1, by omega⟩ ↔ ¬ P ⟨t.1 + 1, by omega⟩] :
    finBreakpointCount P = (@Finset.filter (Fin (n - 1)) _ inst Finset.univ).card := by
  simp only [finBreakpointCount]
  congr 1
  ext t
  simp

/-- Every run of `P` contributes at most `2` breakpoints: `b(P) ≤ 2 * ℓ(P)` (`main.tex:417`). -/
theorem finBreakpointCount_le_two_mul_finIntervalCount {n : ℕ} (P : Fin n → Prop) :
    finBreakpointCount P ≤ 2 * finIntervalCount P := by
  classical
  let E : Finset (Fin (n - 1)) := Finset.univ.filter fun t : Fin (n - 1) ↦
    ¬ P ⟨t.1, by omega⟩ ∧ P ⟨t.1 + 1, by omega⟩
  let X : Finset (Fin (n - 1)) := Finset.univ.filter fun t : Fin (n - 1) ↦
    P ⟨t.1, by omega⟩ ∧ ¬ P ⟨t.1 + 1, by omega⟩
  have hsub : Finset.univ.filter (fun t : Fin (n - 1) ↦
      P ⟨t.1, by omega⟩ ↔ ¬ P ⟨t.1 + 1, by omega⟩) ⊆ E ∪ X := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, E, X] at ht ⊢
    by_cases h0 : P ⟨t.1, by omega⟩
    · exact Or.inr ⟨h0, ht.mp h0⟩
    · have h1 : P ⟨t.1 + 1, by omega⟩ := by
        by_contra hnot; exact h0 (ht.mpr hnot)
      exact Or.inl ⟨h0, h1⟩
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩
  have hstarts_eq : starts.card = finIntervalCount P := by
    simp only [finIntervalCount, starts]
  have hE : E.card ≤ starts.card := by
    refine Finset.card_le_card_of_injOn (fun t : Fin (n - 1) ↦ (⟨t.1 + 1, by omega⟩ : Fin n))
      ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      have ht' := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.2, fun _ ↦ ?_⟩
      simpa using ht'.1
    · intro t₁ _ t₂ _ hEq
      have hv : t₁.1 + 1 = t₂.1 + 1 := congrArg Fin.val hEq
      exact Fin.ext (by omega)
  have hX : X.card ≤ starts.card := by
    let ends : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      P i ∧ ∀ h : i.1 + 1 < n, ¬ P ⟨i.1 + 1, h⟩
    have hX_ends : X.card ≤ ends.card := by
      refine Finset.card_le_card_of_injOn (fun t : Fin (n - 1) ↦ (⟨t.1, by omega⟩ : Fin n))
        ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        have ht' := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht'.1, fun _ ↦ ht'.2⟩
      · intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        exact Fin.ext (congrArg (Fin.val (n := n)) hEq)
    have hends_le : ends.card ≤ starts.card := by
      have hex_start : ∀ j ∈ ends, ∃ s ∈ starts, s ≤ j ∧
          ∀ k : Fin n, s ≤ k → k ≤ j → P k := by
        intro j hj
        have hPj : P j := (Finset.mem_filter.mp hj).2.1
        let S : Finset ℕ := (Finset.range (j.1 + 1)).filter fun a ↦
          ∀ k : Fin n, a ≤ k.1 → k.1 ≤ j.1 → P k
        have hjS : j.1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, fun k h1 h2 ↦ ?_⟩
          exact (Fin.ext (by omega) : k = j) ▸ hPj
        let a := S.min' ⟨j.1, hjS⟩
        have haS : a ∈ S := Finset.min'_mem S ⟨j.1, hjS⟩
        have ha_le : a ≤ j.1 := Finset.min'_le S j.1 hjS
        have ha_lt : a < n := lt_of_le_of_lt ha_le j.2
        have ha_all : ∀ k : Fin n, a ≤ k.1 → k.1 ≤ j.1 → P k := (Finset.mem_filter.mp haS).2
        have ha_prev : ∀ hpos : 0 < a, ¬ P ⟨a - 1, by omega⟩ := fun hpos hprev ↦ by
          have hmem' : a - 1 ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, fun k h1 h2 ↦ ?_⟩
            by_cases hka : k.1 = a - 1
            · exact (Fin.ext hka : k = ⟨a - 1, by omega⟩) ▸ hprev
            · exact ha_all k (by omega) h2
          have hle' := Finset.min'_le S (a - 1) hmem'
          omega
        refine ⟨⟨a, ha_lt⟩, ?_, Fin.mk_le_mk.mpr ha_le, fun k h1 h2 ↦ ha_all k h1 h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_all ⟨a, ha_lt⟩ le_rfl ha_le, ha_prev⟩
      let f : Fin n → Fin n := fun j ↦
        if hj : j ∈ ends then Classical.choose (hex_start j hj) else j
      refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
      · rw [Finset.mem_coe] at hj ⊢
        simp only [f, hj, ↓reduceDIte]
        exact (Classical.choose_spec (hex_start j hj)).1
      · rw [Finset.mem_coe] at hj₁ hj₂
        have hf₁ : f j₁ = Classical.choose (hex_start j₁ hj₁) := by simp [f, hj₁]
        have hf₂ : f j₂ = Classical.choose (hex_start j₂ hj₂) := by simp [f, hj₂]
        have hcs : Classical.choose (hex_start j₁ hj₁) = Classical.choose (hex_start j₂ hj₂) :=
          hf₁.symm.trans (hEq.trans hf₂)
        set s := Classical.choose (hex_start j₁ hj₁)
        have h1 := (Classical.choose_spec (hex_start j₁ hj₁)).2
        have h2 := (Classical.choose_spec (hex_start j₂ hj₂)).2
        have hs1 : s.1 ≤ j₁.1 := h1.1
        have hs2 : s.1 ≤ j₂.1 := hcs ▸ h2.1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hj1_end := (Finset.mem_filter.mp hj₁).2.2
          have hlt' : j₁.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j₂.2
          have hPnext : P ⟨j₁.1 + 1, hlt'⟩ := h2.2 ⟨j₁.1 + 1, hlt'⟩
            (hcs ▸ Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact Nat.succ_le_of_lt hlt))
          exact hj1_end hlt' hPnext
        · have hj2_end := (Finset.mem_filter.mp hj₂).2.2
          have hlt' : j₂.1 + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) j₁.2
          have hPnext : P ⟨j₂.1 + 1, hlt'⟩ := h1.2 ⟨j₂.1 + 1, hlt'⟩
            (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            (Fin.le_iff_val_le_val.mpr (by dsimp; exact Nat.succ_le_of_lt hgt))
          exact hj2_end hlt' hPnext
    exact hX_ends.trans hends_le
  have hbp : finBreakpointCount P ≤ (E ∪ X).card := by
    simp only [finBreakpointCount]; exact Finset.card_le_card hsub
  calc finBreakpointCount P
      ≤ (E ∪ X).card := hbp
    _ ≤ E.card + X.card := Finset.card_union_le E X
    _ ≤ starts.card + starts.card := Nat.add_le_add hE hX
    _ = 2 * finIntervalCount P := by rw [two_mul, hstarts_eq]

/-- Conversely, `2 * ℓ(P) ≤ b(P) + 2`, i.e., `ℓ(P) ≤ b(P) / 2 + 1` (`main.tex:445`). -/
theorem two_mul_finIntervalCount_le_finBreakpointCount_add_two {n : ℕ} (P : Fin n → Prop) :
    2 * finIntervalCount P ≤ finBreakpointCount P + 2 := by
  classical
  let E : Finset (Fin (n - 1)) := Finset.univ.filter fun t : Fin (n - 1) ↦
    ¬ P ⟨t.1, by omega⟩ ∧ P ⟨t.1 + 1, by omega⟩
  let X : Finset (Fin (n - 1)) := Finset.univ.filter fun t : Fin (n - 1) ↦
    P ⟨t.1, by omega⟩ ∧ ¬ P ⟨t.1 + 1, by omega⟩
  have hdisj : Disjoint E X := Finset.disjoint_left.mpr fun t hE hX ↦
    (Finset.mem_filter.mp hE).2.1 (Finset.mem_filter.mp hX).2.1
  have hsub : E ∪ X ⊆ Finset.univ.filter (fun t : Fin (n - 1) ↦
      P ⟨t.1, by omega⟩ ↔ ¬ P ⟨t.1 + 1, by omega⟩) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E, X] at ht ⊢
    rcases ht with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> tauto
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩
  have hstarts_eq : starts.card = finIntervalCount P := by
    simp only [finIntervalCount, starts]
  have hstarts_le_E : starts.card ≤ E.card + 1 := by
    let startsPos := starts.filter (fun i : Fin n ↦ 0 < i.1)
    let startsZero := starts.filter (fun i : Fin n ↦ ¬ 0 < i.1)
    have hsplit : startsPos.card + startsZero.card = starts.card :=
      Finset.card_filter_add_card_filter_not (s := starts) (fun i : Fin n ↦ 0 < i.1)
    have hzero_le : startsZero.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      have ha0 : a.1 = 0 := by have := (Finset.mem_filter.mp ha).2; omega
      have hb0 : b.1 = 0 := by have := (Finset.mem_filter.mp hb).2; omega
      exact Fin.ext (ha0.trans hb0.symm)
    have hpos_le : startsPos.card ≤ E.card := by
      by_cases hne : startsPos.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hn_pos : 0 < n - 1 := by
          have h1 : 0 < i₀.1 := (Finset.mem_filter.mp hi₀).2
          have h2 : i₀.1 < n := i₀.2
          omega
        let f : Fin n → Fin (n - 1) := fun i ↦
          if h : 0 < i.1 then ⟨i.1 - 1, by have := i.2; omega⟩ else ⟨0, hn_pos⟩
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro i hi
          rw [Finset.mem_coe] at hi ⊢
          have hiS := (Finset.mem_filter.mp hi).1
          have hiPos : 0 < i.1 := (Finset.mem_filter.mp hi).2
          have ⟨hPi, hprev⟩ := (Finset.mem_filter.mp hiS).2
          simp only [f, hiPos, ↓reduceDIte]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev hiPos, ?_⟩
          have heq : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp; omega)
          rwa [heq]
        · intro i₁ hi₁ i₂ hi₂ hEq
          rw [Finset.mem_coe] at hi₁ hi₂
          have h1 : 0 < i₁.1 := (Finset.mem_filter.mp hi₁).2
          have h2 : 0 < i₂.1 := (Finset.mem_filter.mp hi₂).2
          simp only [f, h1, h2, ↓reduceDIte] at hEq
          have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val hEq
          exact Fin.ext (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    omega
  have hstarts_le_X : starts.card ≤ X.card + 1 := by
    by_cases hemp : starts.card ≤ 1
    · omega
    · push Not at hemp
      let smax : Fin n := starts.max' (Finset.card_pos.mp (by omega))
      let startsNonMax := starts.erase smax
      have hcard_er : startsNonMax.card + 1 = starts.card :=
        Finset.card_erase_add_one (Finset.max'_mem starts _)
      have hex_exit : ∀ s ∈ startsNonMax, ∃ t ∈ X, s.1 ≤ t.1 ∧
          ∀ k : Fin n, s.1 ≤ k.1 → k.1 ≤ t.1 → P k := by
        intro s hs
        have hs_mem : s ∈ starts := Finset.mem_of_mem_erase hs
        have hs_ne : s ≠ smax := Finset.ne_of_mem_erase hs
        have hs_lt : s < smax := lt_of_le_of_ne (Finset.le_max' starts s hs_mem) hs_ne
        have hPs : P s := (Finset.mem_filter.mp hs_mem).2.1
        have hsmax_pos : 0 < smax.1 := by omega
        have hsmax_prev : ¬ P ⟨smax.1 - 1, by omega⟩ :=
          (Finset.mem_filter.mp (Finset.max'_mem starts _)).2.2 hsmax_pos
        let F : Finset ℕ := (Finset.range smax.1).filter fun a ↦
          ∃ hlt : a < n, s.1 < a ∧ ¬ P ⟨a, hlt⟩
        have hFne : F.Nonempty := by
          refine ⟨smax.1 - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega, ?_, hsmax_prev⟩⟩
          have hne_prev : s.1 ≠ smax.1 - 1 := fun heq ↦
            hsmax_prev ((Fin.ext heq.symm : (⟨smax.1 - 1, by omega⟩ : Fin n) = s) ▸ hPs)
          omega
        let a := F.min' hFne
        have haF : a ∈ F := Finset.min'_mem F hFne
        have ha_lt_smax : a < smax.1 := Finset.mem_range.mp (Finset.mem_filter.mp haF).1
        obtain ⟨ha_lt_n, ha_gt, ha_notP⟩ := (Finset.mem_filter.mp haF).2
        have hall : ∀ k : Fin n, s.1 ≤ k.1 → k.1 ≤ a - 1 → P k := by
          intro k hk1 hk2
          by_cases hks : k.1 = s.1
          · exact (Fin.ext hks : k = s) ▸ hPs
          · by_contra hnotP
            have hkF : k.1 ∈ F := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), k.2, by omega, hnotP⟩
            have hmin := Finset.min'_le F k.1 hkF
            omega
        have ha_sub_lt : a - 1 < n - 1 := by have := smax.2; omega
        refine ⟨⟨a - 1, ha_sub_lt⟩, ?_, by dsimp; omega, hall⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hall ⟨a - 1, by omega⟩ (by dsimp; omega) le_rfl, ?_⟩
        have heq : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha_lt_n⟩ := Fin.ext (by dsimp; omega)
        exact heq ▸ ha_notP
      have hn_pos : 0 < n - 1 := by
        obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < startsNonMax.card)
        obtain ⟨t, _, _, _⟩ := hex_exit s hs
        exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
      let g : Fin n → Fin (n - 1) := fun s ↦
        if hs : s ∈ startsNonMax then Classical.choose (hex_exit s hs) else ⟨0, hn_pos⟩
      have hnm_le : startsNonMax.card ≤ X.card := by
        refine Finset.card_le_card_of_injOn g (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_)
        · rw [Finset.mem_coe] at hs ⊢
          simp only [g, hs, ↓reduceDIte]
          exact (Classical.choose_spec (hex_exit s hs)).1
        · rw [Finset.mem_coe] at hs₁ hs₂
          have hg₁ : g s₁ = Classical.choose (hex_exit s₁ hs₁) := by simp [g, hs₁]
          have hg₂ : g s₂ = Classical.choose (hex_exit s₂ hs₂) := by simp [g, hs₂]
          have hcs : Classical.choose (hex_exit s₁ hs₁) = Classical.choose (hex_exit s₂ hs₂) :=
            hg₁.symm.trans (hEq.trans hg₂)
          set t := Classical.choose (hex_exit s₁ hs₁)
          have h1 := (Classical.choose_spec (hex_exit s₁ hs₁)).2
          have h2 := (Classical.choose_spec (hex_exit s₂ hs₂)).2
          have ht1 : s₁.1 ≤ t.1 := h1.1
          have ht2 : s₂.1 ≤ t.1 := hcs ▸ h2.1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hs2_prev := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₂)).2.2 (by omega)
            exact hs2_prev (h1.2 ⟨s₂.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
          · have hs1_prev := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs₁)).2.2 (by omega)
            exact hs1_prev (h2.2 ⟨s₁.1 - 1, by omega⟩ (by dsimp; omega)
              (by dsimp; rw [← hcs]; omega))
      omega
  have hEX_le : E.card + X.card ≤ finBreakpointCount P := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simp only [finBreakpointCount]
    exact Finset.card_le_card hsub
  rw [← hstarts_eq]
  omega

/-- A subset `I` of `Fin n` is an **order-interval** if it is order-convex: whenever `a, c ∈ I`
and `a ≤ b ≤ c`, we also have `b ∈ I`. -/
def IsIntervalInFin {n : ℕ} (I : Set (Fin n)) : Prop :=
  ∀ ⦃a b c : Fin n⦄, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I

/-- Characterization of `IsIntervalInFin`. -/
theorem isIntervalInFin_iff {n : ℕ} (I : Set (Fin n)) :
    IsIntervalInFin I ↔ ∀ ⦃a b c : Fin n⦄, a ∈ I → c ∈ I → a ≤ b → b ≤ c → b ∈ I := by
  rfl

/-- Every predicate `P : Fin n → Prop` is a disjoint union of `finIntervalCount P` order-intervals
(`IsIntervalInFin`). -/
theorem exists_isIntervalInFin_of_finIntervalCount {n : ℕ} (P : Fin n → Prop) :
    ∃ I : Fin (finIntervalCount P) → Set (Fin n),
      (∀ r, IsIntervalInFin (I r)) ∧
      Pairwise (Function.onFun Disjoint I) ∧
      {i : Fin n | P i} = ⋃ r, I r := by
  classical
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩
  have hcard : starts.card = finIntervalCount P := by
    simp only [finIntervalCount, starts]
  let e : Fin (finIntervalCount P) ≃o starts := starts.orderIsoOfFin hcard
  let I : Fin (finIntervalCount P) → Set (Fin n) := fun r ↦
    {j : Fin n | (e r).1 ≤ j ∧ ∀ k : Fin n, (e r).1 ≤ k → k ≤ j → P k}
  refine ⟨I, ?_, ?_, ?_⟩
  · intro r a b c ha hc hab hbc
    exact ⟨ha.1.trans hab, fun k hk1 hk2 ↦ hc.2 k hk1 (hk2.trans hbc)⟩
  · intro r₁ r₂ hne
    change Disjoint (I r₁) (I r₂)
    rw [Set.disjoint_left]
    intro j hj₁ hj₂
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this hne.symm hj₂ hj₁ (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
    have hlt_e : (e r₁).1.1 < (e r₂).1.1 := e.strictMono hlt
    have hs2_prev : ¬ P ⟨(e r₂).1.1 - 1, by omega⟩ :=
      (Finset.mem_filter.mp (e r₂).2).2.2 (by omega)
    have hPprev : P ⟨(e r₂).1.1 - 1, by omega⟩ :=
      hj₁.2 ⟨(e r₂).1.1 - 1, by omega⟩
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
        (Fin.le_iff_val_le_val.mpr (by dsimp; have : (e r₂).1.1 ≤ j.1 := hj₂.1; omega))
    exact hs2_prev hPprev
  · ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, I]
    constructor
    · intro hPj
      let S : Finset ℕ := (Finset.range (j.1 + 1)).filter fun a ↦
        ∀ k : Fin n, a ≤ k.1 → k.1 ≤ j.1 → P k
      have hjS : j.1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun k h1 h2 ↦ ?_⟩
        exact (Fin.ext (by omega) : k = j) ▸ hPj
      let a := S.min' ⟨j.1, hjS⟩
      have haS : a ∈ S := Finset.min'_mem S ⟨j.1, hjS⟩
      have ha_le : a ≤ j.1 := Finset.min'_le S j.1 hjS
      have ha_lt : a < n := lt_of_le_of_lt ha_le j.2
      have ha_all : ∀ k : Fin n, a ≤ k.1 → k.1 ≤ j.1 → P k := (Finset.mem_filter.mp haS).2
      have ha_start : (⟨a, ha_lt⟩ : Fin n) ∈ starts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_all ⟨a, ha_lt⟩ le_rfl ha_le,
          fun hpos hprev ↦ ?_⟩
        have hmem' : a - 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, fun k h1 h2 ↦ ?_⟩
          by_cases hka : k.1 = a - 1
          · exact (Fin.ext hka : k = ⟨a - 1, by omega⟩) ▸ hprev
          · exact ha_all k (by omega) h2
        have hmin' := Finset.min'_le S (a - 1) hmem'
        have hpos' : 0 < a := hpos
        omega
      refine ⟨e.symm ⟨⟨a, ha_lt⟩, ha_start⟩, ?_⟩
      simp only [OrderIso.apply_symm_apply]
      exact ⟨Fin.mk_le_mk.mpr ha_le, fun k h1 h2 ↦ ha_all k h1 h2⟩
    · rintro ⟨r, hle, hall⟩
      exact hall j hle le_rfl

/-- Conversely, if `{i : Fin n | P i}` is a union of `k` order-intervals, then
`finIntervalCount P ≤ k`. -/
theorem finIntervalCount_le_of_iUnion_isIntervalInFin {n k : ℕ} {P : Fin n → Prop}
    {I : Fin k → Set (Fin n)} (hI : ∀ r, IsIntervalInFin (I r))
    (hEq : {i : Fin n | P i} = ⋃ r, I r) : finIntervalCount P ≤ k := by
  classical
  let starts : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    P i ∧ ∀ h : 0 < i.1, ¬ P ⟨i.1 - 1, by omega⟩
  have hstarts_eq : starts.card = finIntervalCount P := by
    simp only [finIntervalCount, starts]
  have hex : ∀ s ∈ starts, ∃ r : Fin k, s ∈ I r := by
    intro s hs
    have hPs : P s := (Finset.mem_filter.mp hs).2.1
    have hmem : s ∈ ⋃ r, I r := hEq ▸ hPs
    exact Set.mem_iUnion.mp hmem
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : starts = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨r, _⟩ := hex s hs
      exact r.elim0
    rw [← hstarts_eq, hemp]; exact le_rfl
  · let g : Fin n → Fin k := fun s ↦
      if hs : s ∈ starts then Classical.choose (hex s hs) else ⟨0, hk⟩
    have hinj : Set.InjOn g starts := by
      intro s₁ hs₁ s₂ hs₂ hEqg
      rw [Finset.mem_coe] at hs₁ hs₂
      have hg₁ : g s₁ = Classical.choose (hex s₁ hs₁) := by simp [g, hs₁]
      have hg₂ : g s₂ = Classical.choose (hex s₂ hs₂) := by simp [g, hs₂]
      have hcs : Classical.choose (hex s₁ hs₁) = Classical.choose (hex s₂ hs₂) :=
        hg₁.symm.trans (hEqg.trans hg₂)
      set r := Classical.choose (hex s₁ hs₁)
      have h1 : s₁ ∈ I r := Classical.choose_spec (hex s₁ hs₁)
      have h2 : s₂ ∈ I r := hcs ▸ Classical.choose_spec (hex s₂ hs₂)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmid : (⟨s₂.1 - 1, by omega⟩ : Fin n) ∈ I r :=
          hI r h1 h2 (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
        have hPmid : P ⟨s₂.1 - 1, by omega⟩ := by
          have hmem : (⟨s₂.1 - 1, by omega⟩ : Fin n) ∈ {i : Fin n | P i} := by
            rw [hEq]; exact Set.mem_iUnion.mpr ⟨r, hmid⟩
          exact hmem
        exact (Finset.mem_filter.mp hs₂).2.2 (by omega) hPmid
      · have hmid : (⟨s₁.1 - 1, by omega⟩ : Fin n) ∈ I r :=
          hI r h2 h1 (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))
        have hPmid : P ⟨s₁.1 - 1, by omega⟩ := by
          have hmem : (⟨s₁.1 - 1, by omega⟩ : Fin n) ∈ {i : Fin n | P i} := by
            rw [hEq]; exact Set.mem_iUnion.mpr ⟨r, hmid⟩
          exact hmem
        exact (Finset.mem_filter.mp hs₁).2.2 (by omega) hPmid
    calc finIntervalCount P = starts.card := hstarts_eq.symm
      _ ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = k := by simp

/-- Restricting a predicate along an order-embedding `emb : Fin m ↪o Fin n` cannot increase
`finIntervalCount`. -/
theorem finIntervalCount_comp_orderEmbedding_le {m n : ℕ} (P : Fin n → Prop)
    (emb : Fin m ↪o Fin n) : finIntervalCount (fun j ↦ P (emb j)) ≤ finIntervalCount P := by
  obtain ⟨I, hI_int, _, hI_eq⟩ := exists_isIntervalInFin_of_finIntervalCount P
  refine finIntervalCount_le_of_iUnion_isIntervalInFin
    (I := fun r ↦ emb ⁻¹' I r) (fun r a b c ha hc hab hbc ↦
      hI_int r ha hc (emb.map_rel_iff.mpr hab) (emb.map_rel_iff.mpr hbc)) ?_
  ext j
  have hmem : emb j ∈ {i : Fin n | P i} ↔ emb j ∈ ⋃ r, I r := by rw [hI_eq]
  simpa [Set.mem_iUnion] using hmem

/-- The number of maximal intervals `ℓ_σ(v)` of the open neighborhood `N(v)` in a linear vertex
ordering `σ : Fin n ≃ V` (`main.tex:276-277`). -/
noncomputable def intervalCount (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) (v : V) : ℕ :=
  finIntervalCount (fun i : Fin n ↦ G.Adj v (σ i))

/-- Characterization of `intervalCount` via `finIntervalCount`. -/
theorem intervalCount_eq (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) (v : V) :
    intervalCount G σ v = finIntervalCount (fun i : Fin n ↦ G.Adj v (σ i)) := by
  rfl

/-- The number of breakpoints `b_σ(v)` of `N(v)` in a linear vertex ordering `σ : Fin n ≃ V`
(`main.tex:417`). -/
noncomputable def breakpointCount (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) (v : V) : ℕ :=
  finBreakpointCount (fun i : Fin n ↦ G.Adj v (σ i))

/-- Characterization of `breakpointCount` via `finBreakpointCount`. -/
theorem breakpointCount_eq (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) (v : V) :
    breakpointCount G σ v = finBreakpointCount (fun i : Fin n ↦ G.Adj v (σ i)) := by
  rfl

/-- `b_σ(v) ≤ 2 * ℓ_σ(v)` (`main.tex:417`). -/
theorem breakpointCount_le_two_mul_intervalCount (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)
    (v : V) : breakpointCount G σ v ≤ 2 * intervalCount G σ v :=
  finBreakpointCount_le_two_mul_finIntervalCount _

/-- `2 * ℓ_σ(v) ≤ b_σ(v) + 2` (`main.tex:445`). -/
theorem two_mul_intervalCount_le_breakpointCount_add_two (G : SimpleGraph V) {n : ℕ}
    (σ : Fin n ≃ V) (v : V) : 2 * intervalCount G σ v ≤ breakpointCount G σ v + 2 :=
  two_mul_finIntervalCount_le_finBreakpointCount_add_two _

/-- A linear vertex ordering `σ : Fin n ≃ V` witnesses **contiguity at most `k`** for `G` if every
vertex's open neighborhood in index space `Fin n` is a union of `k` order-intervals. -/
def HasContiguityOrdering (G : SimpleGraph V) (k : ℕ) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ v : V, ∃ P : Fin k → Set (Fin n),
    (∀ r, IsIntervalInFin (P r)) ∧ {i : Fin n | G.Adj v (σ i)} = ⋃ r, P r

/-- `HasContiguityOrdering G k σ` holds iff `∀ v, intervalCount G σ v ≤ k`. -/
theorem hasContiguityOrdering_iff_forall_intervalCount_le (G : SimpleGraph V) (k : ℕ)
    {n : ℕ} (σ : Fin n ≃ V) :
    HasContiguityOrdering G k σ ↔ ∀ v : V, intervalCount G σ v ≤ k := by
  constructor
  · intro h v
    obtain ⟨I, hI_int, hI_eq⟩ := h v
    exact finIntervalCount_le_of_iUnion_isIntervalInFin hI_int hI_eq
  · intro h v
    obtain ⟨I, hI_int, _, hI_eq⟩ := exists_isIntervalInFin_of_finIntervalCount
      (fun i : Fin n ↦ G.Adj v (σ i))
    let k₀ := intervalCount G σ v
    have hk₀ : k₀ ≤ k := h v
    refine ⟨fun r : Fin k ↦ if hr : r.1 < k₀ then I ⟨r.1, hr⟩ else ∅, fun r ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hr
      · exact hI_int ⟨r.1, hr⟩
      · intro _ _ _ ha _ _ _; exact False.elim ha
    · rw [hI_eq]; ext i; simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨⟨r.1, r.2.trans_le hk₀⟩, ?_⟩
        dsimp only
        split_ifs with hlt
        · exact hr
        · exact absurd r.2 hlt
      · rintro ⟨r, hr⟩
        split_ifs at hr with hlt
        · exact ⟨⟨r.1, hlt⟩, hr⟩
        · exact False.elim hr

/-- The **contiguity** `ℓ(G) = min_σ max_v ℓ_σ(v)` of a finite graph `G` (`main.tex:280`). -/
noncomputable def contiguity [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ σ : Fin (Fintype.card V) ≃ V, ∀ v : V, intervalCount G σ v ≤ k}

/-- `contiguity G ≤ k` iff there exists an ordering `σ` with `intervalCount G σ v ≤ k` for all
`v`. -/
theorem contiguity_le_iff_exists_ordering [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    contiguity G ≤ k ↔
      ∃ σ : Fin (Fintype.card V) ≃ V, ∀ v : V, intervalCount G σ v ≤ k := by
  have hne : {m : ℕ | ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ v : V, intervalCount G σ v ≤ m}.Nonempty := by
    refine ⟨Fintype.card V, (Fintype.equivFin V).symm, fun v ↦ ?_⟩
    classical
    simp only [intervalCount, finIntervalCount]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  constructor
  · intro hle
    obtain ⟨σ, hσ⟩ := Nat.sInf_mem hne
    exact ⟨σ, fun v ↦ (hσ v).trans hle⟩
  · intro hk
    exact Nat.sInf_le hk

/-- Every finite graph admits an optimal ordering achieving its `contiguity`. -/
theorem exists_optimal_contiguity_ordering [Fintype V] (G : SimpleGraph V) :
    ∃ σ : Fin (Fintype.card V) ≃ V, ∀ v : V, intervalCount G σ v ≤ contiguity G :=
  (contiguity_le_iff_exists_ordering G (contiguity G)).mp le_rfl

/-- An isolated vertex has `intervalCount G σ v = 0`. -/
theorem intervalCount_eq_zero_of_isolated (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)
    {v : V} (hv : ∀ u : V, ¬ G.Adj v u) : intervalCount G σ v = 0 := by
  classical
  simp only [intervalCount, finIntervalCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  exact hv (σ i) h.1

/-- Every non-isolated vertex has `1 ≤ intervalCount G σ v`. -/
theorem one_le_intervalCount_of_adj (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V)
    {v u : V} (hvu : G.Adj v u) : 1 ≤ intervalCount G σ v := by
  by_contra hlt
  have h0 : intervalCount G σ v = 0 := by omega
  obtain ⟨I, _, _, hEq⟩ := exists_isIntervalInFin_of_finIntervalCount
    (fun i : Fin n ↦ G.Adj v (σ i))
  have hmem : σ.symm u ∈ {i : Fin n | G.Adj v (σ i)} := by simpa using hvu
  rw [hEq] at hmem
  obtain ⟨r, _⟩ := Set.mem_iUnion.mp hmem
  exact Nat.not_lt_zero r.1 (h0 ▸ r.2)

/-- The **total contiguity** `t(G) = min_σ ∑_{v ∈ V} ℓ_σ(v)` of a finite graph `G`
(`main.tex:360`). -/
noncomputable def totalContiguity [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | ∃ σ : Fin (Fintype.card V) ≃ V, ∑ v : V, intervalCount G σ v = t}

/-- Existence of an ordering achieving `totalContiguity G`. -/
theorem exists_optimal_totalContiguity_ordering [Fintype V] (G : SimpleGraph V) :
    ∃ σ : Fin (Fintype.card V) ≃ V, ∑ v : V, intervalCount G σ v = totalContiguity G := by
  have hne : {t : ℕ | ∃ σ : Fin (Fintype.card V) ≃ V, ∑ v : V, intervalCount G σ v = t}.Nonempty :=
    ⟨∑ v : V, intervalCount G (Fintype.equivFin V).symm v, (Fintype.equivFin V).symm, rfl⟩
  exact Nat.sInf_mem hne

/-- `totalContiguity G ≤ ∑ v, intervalCount G σ v` for any ordering `σ`. -/
theorem totalContiguity_le_sum_intervalCount [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : totalContiguity G ≤ ∑ v : V, intervalCount G σ v :=
  Nat.sInf_le ⟨σ, rfl⟩

/-- `totalContiguity G ≤ |V| * contiguity G` (`main.tex:403`). -/
theorem totalContiguity_le_card_mul_contiguity [Fintype V] (G : SimpleGraph V) :
    totalContiguity G ≤ Fintype.card V * contiguity G := by
  obtain ⟨σ, hσ⟩ := exists_optimal_contiguity_ordering G
  calc totalContiguity G
      ≤ ∑ v : V, intervalCount G σ v := totalContiguity_le_sum_intervalCount G σ
    _ ≤ ∑ _v : V, contiguity G := Finset.sum_le_sum fun v _ ↦ hσ v
    _ = Fintype.card V * contiguity G := by simp

/-- If `G` has no isolated vertices, then `|V| ≤ totalContiguity G` (`main.tex:369`). -/
theorem card_le_totalContiguity_of_no_isolated [Fintype V] (G : SimpleGraph V)
    (hnoiso : ∀ v : V, ∃ u : V, G.Adj v u) : Fintype.card V ≤ totalContiguity G := by
  obtain ⟨σ, hσ⟩ := exists_optimal_totalContiguity_ordering G
  rw [← hσ]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, intervalCount G σ v := Finset.sum_le_sum fun v _ ↦ by
        obtain ⟨u, hu⟩ := hnoiso v
        exact one_le_intervalCount_of_adj G σ hu

/-- Total contiguity does not increase when restricting to an induced subgraph `G.induce S`. -/
theorem totalContiguity_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype S] :
    totalContiguity (G.induce S) ≤ totalContiguity G := by
  classical
  obtain ⟨σ, hσ⟩ := exists_optimal_totalContiguity_ordering G
  let T : Finset (Fin (Fintype.card V)) := Finset.univ.filter fun i ↦ σ i ∈ S
  have hT_card : T.card = Fintype.card S := by
    refine Finset.card_bij (fun i hi ↦ (⟨σ i, (Finset.mem_filter.mp hi).2⟩ : S))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ hEq ↦ σ.injective (congrArg Subtype.val hEq)) ?_
    intro x _
    exact ⟨σ.symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Subtype.ext (σ.apply_symm_apply x.1)⟩
  let oIso : Fin (Fintype.card S) ≃o T := T.orderIsoOfFin hT_card
  let emb : Fin (Fintype.card S) ↪o Fin (Fintype.card V) := T.orderEmbOfFin hT_card
  have hemb_eq : ∀ j : Fin (Fintype.card S), emb j = (oIso j).1 := fun _ ↦ rfl
  let τ : Fin (Fintype.card S) ≃ S :=
    { toFun := fun j ↦ ⟨σ (oIso j).1, (Finset.mem_filter.mp (oIso j).2).2⟩
      invFun := fun x ↦ oIso.symm ⟨σ.symm x.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun j ↦ by
        apply oIso.injective
        apply Subtype.ext
        simp
      right_inv := fun x ↦ by
        apply Subtype.ext
        simp }
  calc totalContiguity (G.induce S)
      ≤ ∑ x : S, intervalCount (G.induce S) τ x := totalContiguity_le_sum_intervalCount _ τ
    _ ≤ ∑ x : S, intervalCount G σ x.1 := Finset.sum_le_sum fun x _ ↦
        finIntervalCount_comp_orderEmbedding_le (fun i ↦ G.Adj x.1 (σ i)) emb
    _ ≤ ∑ v : V, intervalCount G σ v := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ S)) (by simp)]
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ = totalContiguity G := hσ

private lemma totalContiguity_le_of_iso [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H) :
    totalContiguity H ≤ totalContiguity G := by
  obtain ⟨σ, hσ⟩ := exists_optimal_totalContiguity_ordering G
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr iso.toEquiv
  let τ : Fin (Fintype.card W) ≃ W := (Fin.castOrderIso hcard.symm).toEquiv.trans
    (σ.trans iso.toEquiv)
  calc totalContiguity H
      ≤ ∑ w : W, intervalCount H τ w := totalContiguity_le_sum_intervalCount H τ
    _ = ∑ v : V, intervalCount G σ v := by
        refine Fintype.sum_equiv iso.symm.toEquiv _ _ fun w ↦ ?_
        classical
        simp only [intervalCount, finIntervalCount]
        refine Finset.card_bij (fun i _ ↦ Fin.cast hcard.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          refine ⟨?_, fun hpos hadj ↦ ?_⟩
          · have h1 : H.Adj w (iso (σ (Fin.cast hcard.symm i))) := hi.1
            have := iso.symm.map_rel_iff.mpr h1
            simpa using this
          · apply hi.2 hpos
            have h1 := iso.map_rel_iff.mpr hadj
            simpa [τ] using h1
        · intro i₁ _ i₂ _ hEq
          exact Fin.ext (by simpa using congrArg Fin.val hEq)
        · intro j hj
          refine ⟨Fin.cast hcard j, ?_, by ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          refine ⟨?_, fun hpos hadj ↦ ?_⟩
          · have h1 := iso.map_rel_iff.mpr hj.1
            simpa [τ] using h1
          · apply hj.2 hpos
            have h1 := iso.symm.map_rel_iff.mpr hadj
            simpa [τ] using h1
    _ = totalContiguity G := hσ

/-- Total contiguity is invariant under graph isomorphisms. -/
theorem totalContiguity_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : totalContiguity G = totalContiguity H :=
  le_antisymm (totalContiguity_le_of_iso e.symm) (totalContiguity_le_of_iso e)

end IntervalAndBreakpoints

/-! ### 4. Neighborhood Hamming Distance and Spanning Tree Weight -/

section NeighborhoodHamming

variable {V : Type*}

/-- The characteristic vector in `V → Bool` of the open neighborhood `N(u)` of vertex `u`
(`main.tex:405`). -/
noncomputable def neighborhoodCharVec (G : SimpleGraph V) (u : V) : V → Bool := by
  classical exact fun v ↦ decide (G.Adj u v)

/-- The Hamming distance `|N(u) Δ N(w)|` between the open neighborhoods of `u` and `w`
(`main.tex:405`). -/
noncomputable def neighborhoodHammingDist [Fintype V] (G : SimpleGraph V) (u w : V) : ℕ :=
  hammingDist (neighborhoodCharVec G u) (neighborhoodCharVec G w)

/-- Explicit filter-cardinality formula for `neighborhoodHammingDist`. -/
theorem neighborhoodHammingDist_eq_card_filter [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u w : V) :
    neighborhoodHammingDist G u w =
      (Finset.univ.filter fun v : V ↦ G.Adj v u ↔ ¬ G.Adj v w).card := by
  classical
  simp only [neighborhoodHammingDist, hammingDist, neighborhoodCharVec]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, decide_eq_decide]
  rw [G.adj_comm u v, G.adj_comm w v]
  tauto

/-- Symmetry of `neighborhoodHammingDist`. -/
theorem neighborhoodHammingDist_comm [Fintype V] (G : SimpleGraph V) (u w : V) :
    neighborhoodHammingDist G u w = neighborhoodHammingDist G w u :=
  hammingDist_comm _ _

/-- `neighborhoodHammingDist G u u = 0`. -/
@[simp]
theorem neighborhoodHammingDist_self [Fintype V] (G : SimpleGraph V) (u : V) :
    neighborhoodHammingDist G u u = 0 :=
  hammingDist_self _

/-- Triangle inequality for `neighborhoodHammingDist` (`main.tex:439`). -/
theorem neighborhoodHammingDist_triangle [Fintype V] (G : SimpleGraph V) (u v w : V) :
    neighborhoodHammingDist G u w ≤
      neighborhoodHammingDist G u v + neighborhoodHammingDist G v w :=
  hammingDist_triangle _ _ _

/-- The weight `∑_{uw ∈ E(T)} |N(u) Δ N(w)|` of a graph (typically a spanning tree) `T` on `V`
with respect to the neighborhood Hamming metric of `G` (`main.tex:407`). -/
noncomputable def spanningTreeHammingWeight [Fintype V] (G T : SimpleGraph V) : ℕ := by
  classical
  exact ∑ e ∈ T.edgeFinset, Sym2.lift ⟨neighborhoodHammingDist G, neighborhoodHammingDist_comm G⟩ e

/-- Explicit edge-sum formula for `spanningTreeHammingWeight`. -/
theorem spanningTreeHammingWeight_eq [Fintype V] (G T : SimpleGraph V) [DecidableRel T.Adj] :
    spanningTreeHammingWeight G T =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨neighborhoodHammingDist G, neighborhoodHammingDist_comm G⟩ e := by
  simp only [spanningTreeHammingWeight]
  congr 1
  ext e
  simp

/-- The **minimum spanning tree weight** on `V` with respect to the neighborhood Hamming distance
of `G` (`main.tex:414`). -/
noncomputable def minSpanningTreeHammingWeight [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {W : ℕ | ∃ T : SimpleGraph V, T.IsTree ∧ spanningTreeHammingWeight G T = W}

/-- `minSpanningTreeHammingWeight G ≤ spanningTreeHammingWeight G T` for any spanning tree `T`. -/
theorem minSpanningTreeHammingWeight_le [Fintype V] (G T : SimpleGraph V) (hT : T.IsTree) :
    minSpanningTreeHammingWeight G ≤ spanningTreeHammingWeight G T :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- Existence of a spanning tree achieving `minSpanningTreeHammingWeight G` (when `V` is
nonempty). -/
theorem exists_minSpanningTreeHammingWeight [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ T : SimpleGraph V, T.IsTree ∧
      spanningTreeHammingWeight G T = minSpanningTreeHammingWeight G := by
  classical
  have hne : {W : ℕ | ∃ T : SimpleGraph V,
      T.IsTree ∧ spanningTreeHammingWeight G T = W}.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let star : SimpleGraph V :=
      { Adj := fun u w ↦ (u = v₀ ∧ w ≠ v₀) ∨ (w = v₀ ∧ u ≠ v₀)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩ }
    have hconn : star.Connected := by
      refine SimpleGraph.Connected.mk fun u w ↦ ?_
      by_cases hu : u = v₀
      · by_cases hw : w = v₀
        · rw [hu, hw]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨hu, hw⟩)
      · have h1 : star.Reachable u v₀ := SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hu⟩)
        by_cases hw : w = v₀
        · rw [hw]; exact h1
        · exact h1.trans (SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩))
    have hacyc : star.IsAcyclic := by
      intro u p hp
      have hlen : 3 ≤ p.length := hp.three_le_length
      have hstep : ∀ {a b : V}, star.Adj a b → a = v₀ ∨ b = v₀ := fun h ↦
        h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
      match p with
      | .nil => simp at hlen
      | .cons _ .nil => simp at hlen
      | .cons _ (.cons _ .nil) => simp at hlen
      | .cons (v := x) h1 (.cons (v := y) h2 (.cons (v := z) h3 s)) =>
        have hnodup := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
          List.mem_cons] at hnodup
        rcases hstep h1 with hu0 | hx0
        · have hxne : x ≠ v₀ := by rw [← hu0]; exact h1.ne.symm
          have hy0 : y = v₀ := (hstep h2).resolve_left hxne
          have hmem : y ∈ s.support := by
            have hyu : y = u := hy0.trans hu0.symm
            rw [hyu]
            exact SimpleGraph.Walk.end_mem_support s
          exact hnodup.2.1 hmem
        · have hyne : y ≠ v₀ := by rw [← hx0]; exact h2.ne.symm
          have hz0 : z = v₀ := (hstep h3).resolve_left hyne
          have hmem : x ∈ s.support := by
            have hxz : x = z := hx0.trans hz0.symm
            rw [hxz]
            exact SimpleGraph.Walk.start_mem_support s
          exact hnodup.1 (Or.inr hmem)
    exact ⟨spanningTreeHammingWeight G star, star, ⟨hconn, hacyc⟩, rfl⟩
  exact Nat.sInf_mem hne

/-- Double-counting identity for the Hamming weight of a path `σ(0) - σ(1) - ... - σ(n - 1)`
(`main.tex:420-425`): `∑_{t} |N(σ t) Δ N(σ (t + 1))| = ∑_v b_σ(v)`. -/
theorem sum_path_neighborhoodHammingDist_eq_sum_breakpointCount [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (σ : Fin n ≃ V) :
    (∑ t : Fin (n - 1),
      neighborhoodHammingDist G (σ ⟨t.1, by omega⟩) (σ ⟨t.1 + 1, by omega⟩)) =
      ∑ v : V, breakpointCount G σ v := by
  classical
  have h1 : ∀ t : Fin (n - 1),
      neighborhoodHammingDist G (σ ⟨t.1, by omega⟩) (σ ⟨t.1 + 1, by omega⟩) =
        ∑ v : V, if (G.Adj v (σ ⟨t.1, by omega⟩) ↔ ¬ G.Adj v (σ ⟨t.1 + 1, by omega⟩))
          then 1 else 0 := fun t ↦ by
    rw [neighborhoodHammingDist_eq_card_filter, Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [breakpointCount, finBreakpointCount, Finset.card_filter]

end NeighborhoodHamming

end Papers.arxiv_2606_09785
