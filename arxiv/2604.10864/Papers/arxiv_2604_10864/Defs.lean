module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

import Mathlib.Data.Fin.Rev

/-!
# Core Definitions for Zero-Sum Ramsey Numbers of $d$-Degenerate Graphs (`arXiv:2604.10864`)

This module introduces the foundational combinatorial definitions and API lemmas for Andrey
Shapiro's paper *"A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs in
$\mathbb{Z}_p$"* (`arXiv:2604.10864`, `main.tex`):

1. Totalized edge colors `edgeColor` on `TopEdgeLabeling R Γ`, star color sums `starColorSum`,
   vertex-coloring sums `vertexColorSum`, relative degrees `relDegree`, and neighborhood images
   `neighborImage` under partial embeddings `f : {u : V // u ∉ J} ↪ R`.
2. Joint neighborhoods `jointNeighborFinset` in a finite simple graph.
3. Forward degeneracy orderings `IsForwardDegeneracyOrdering` (`|N^+(v_i)| ≤ d`), reversal
   equivalence with `SimpleGraph.IsDegeneracyOrdering`, induced degeneracy on finsets, and
   edge-count preservation on non-isolated vertices.

## Main declarations

- `Papers.arxiv_2604_10864.edgeColor`, `Papers.arxiv_2604_10864.starColorSum`,
  `Papers.arxiv_2604_10864.vertexColorSum`, `Papers.arxiv_2604_10864.relDegree`,
  `Papers.arxiv_2604_10864.sum_relDegree_comm`, `Papers.arxiv_2604_10864.neighborImage`,
  `Papers.arxiv_2604_10864.card_neighborImage_of_isIndepSet`
- `Papers.arxiv_2604_10864.jointNeighborFinset`,
  `Papers.arxiv_2604_10864.card_jointNeighborFinset_le`
- `Papers.arxiv_2604_10864.IsForwardDegeneracyOrdering`,
  `Papers.arxiv_2604_10864.forwardNeighborFinset`,
  `Papers.arxiv_2604_10864.isForwardDegeneracyOrdering_revPerm_iff`,
  `Papers.arxiv_2604_10864.exists_forwardDegeneracyOrdering`,
  `Papers.arxiv_2604_10864.exists_forwardDegeneracyOrdering_fintype`,
  `Papers.arxiv_2604_10864.isDegenerate_induce_finset`,
  `Papers.arxiv_2604_10864.card_edgeFinset_nonisolated_eq`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 1, Definition 1.2 (lines 264–266): `IsForwardDegeneracyOrdering`,
    `exists_forwardDegeneracyOrdering`.
  - Section 2.1, Terminology (lines 297–299): `edgeColor`, `starColorSum`, `vertexColorSum`,
    `relDegree`, `neighborImage`.
  - Section 2.2, Proof of Lemma `\ref{blueprint_extraction}` (lines 312–314):
    `isDegenerate_induce_finset`, `card_edgeFinset_nonisolated_eq`.
  - Section 3.1, Lemma `\ref{lem:mono}` (lines 352–355): `jointNeighborFinset`.

## Formalization Notes

None in this module; see `Papers/arxiv_2604_10864/Errata.lean` for the `\ref{lem:mono}` boundary
counterexample.
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset

/-! ### Edge Colors, Star Color Sums, Vertex Color Sums, and Relative Degrees -/

section EdgeColoring

/-- Totalized edge color on vertex pairs of a complete graph on `R`, returning `0` on the
diagonal `x = y` and `c.get x y h` on distinct vertices `x ≠ y`. -/
def edgeColor {R Γ : Type*} [Zero Γ] [DecidableEq R] (c : TopEdgeLabeling R Γ)
    (x y : R) : Γ :=
  if h : x = y then 0 else c.get x y h

/-- Definitional expansion of `edgeColor`. -/
theorem edgeColor_def {R Γ : Type*} [Zero Γ] [DecidableEq R] (c : TopEdgeLabeling R Γ)
    (x y : R) : edgeColor c x y = if h : x = y then 0 else c.get x y h := by rfl

/-- The diagonal color `edgeColor c x x` vanishes. -/
@[simp]
theorem edgeColor_self {R Γ : Type*} [Zero Γ] [DecidableEq R] (c : TopEdgeLabeling R Γ)
    (x : R) : edgeColor c x x = 0 := by
  simp [edgeColor]

/-- Off the diagonal `x ≠ y`, `edgeColor` agrees with `TopEdgeLabeling.get`. -/
theorem edgeColor_eq_get {R Γ : Type*} [Zero Γ] [DecidableEq R] (c : TopEdgeLabeling R Γ)
    {x y : R} (h : x ≠ y) : edgeColor c x y = c.get x y h := by
  simp [edgeColor, h]

/-- Symmetry of `edgeColor` in its two vertex arguments. -/
theorem edgeColor_comm {R Γ : Type*} [Zero Γ] [DecidableEq R] (c : TopEdgeLabeling R Γ)
    (x y : R) : edgeColor c x y = edgeColor c y x := by
  by_cases h : x = y
  · subst h; simp
  · rw [edgeColor_eq_get _ h, edgeColor_eq_get _ (Ne.symm h), EdgeLabeling.get_comm]

/-- Sum of edge colors from a vertex `y` to all vertices in a finite set `X`. -/
def starColorSum {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) (X : Finset R) : Γ :=
  ∑ x ∈ X, edgeColor c y x

/-- Definitional expansion of `starColorSum`. -/
theorem starColorSum_def {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) (X : Finset R) :
    starColorSum c y X = ∑ x ∈ X, edgeColor c y x := by rfl

/-- The star color sum over the empty set is `0`. -/
@[simp]
theorem starColorSum_empty {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) : starColorSum c y ∅ = 0 := by
  simp [starColorSum]

/-- The star color sum over a singleton `{x}` is `edgeColor c y x`. -/
@[simp]
theorem starColorSum_singleton {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y x : R) :
    starColorSum c y {x} = edgeColor c y x := by
  simp [starColorSum]

/-- Inserting a fresh vertex `x ∉ X` adds `edgeColor c y x` to `starColorSum c y X`. -/
theorem starColorSum_insert {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) {x : R} {X : Finset R} (hx : x ∉ X) :
    starColorSum c y (insert x X) = edgeColor c y x + starColorSum c y X := by
  simp [starColorSum, Finset.sum_insert hx]

/-- Splitting out a vertex `x ∈ X` from `starColorSum c y X`. -/
theorem starColorSum_erase {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) {x : R} {X : Finset R} (hx : x ∈ X) :
    edgeColor c y x + starColorSum c y (X.erase x) = starColorSum c y X := by
  simp [starColorSum, Finset.add_sum_erase X (edgeColor c y) hx]

/-- Subtraction form of `starColorSum_erase` in an `AddCommGroup`. -/
theorem starColorSum_erase_eq_sub {R Γ : Type*} [AddCommGroup Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) {x : R} {X : Finset R} (hx : x ∈ X) :
    starColorSum c y (X.erase x) = starColorSum c y X - edgeColor c y x :=
  eq_sub_of_add_eq' (starColorSum_erase c y hx)

/-- Evaluation of `starColorSum` on an injective image `S.image f`. -/
theorem starColorSum_image {α R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) {S : Finset α} {f : α → R} (hf : Set.InjOn f S) :
    starColorSum c y (S.image f) = ∑ a ∈ S, edgeColor c y (f a) := by
  simp [starColorSum, Finset.sum_image hf]

/-- Additivity of `starColorSum` over disjoint unions. -/
theorem starColorSum_union_disjoint {R Γ : Type*} [AddCommMonoid Γ] [DecidableEq R]
    (c : TopEdgeLabeling R Γ) (y : R) {X Y : Finset R} (hXY : Disjoint X Y) :
    starColorSum c y (X ∪ Y) = starColorSum c y X + starColorSum c y Y := by
  simp [starColorSum, Finset.sum_union hXY]

/-- Sum of a vertex coloring `C : R → Γ` over a finite vertex set `X`. -/
def vertexColorSum {R Γ : Type*} [AddCommMonoid Γ] (C : R → Γ) (X : Finset R) : Γ :=
  ∑ x ∈ X, C x

/-- Definitional expansion of `vertexColorSum`. -/
theorem vertexColorSum_def {R Γ : Type*} [AddCommMonoid Γ] (C : R → Γ) (X : Finset R) :
    vertexColorSum C X = ∑ x ∈ X, C x := by rfl

/-- The vertex color sum over the empty set is `0`. -/
@[simp]
theorem vertexColorSum_empty {R Γ : Type*} [AddCommMonoid Γ] (C : R → Γ) :
    vertexColorSum C ∅ = 0 := by
  simp [vertexColorSum]

/-- The vertex color sum over a singleton `{x}` is `C x`. -/
@[simp]
theorem vertexColorSum_singleton {R Γ : Type*} [AddCommMonoid Γ] (C : R → Γ) (x : R) :
    vertexColorSum C {x} = C x := by
  simp [vertexColorSum]

/-- Relative degree `d(v, Y)` of a vertex `v` into a finite vertex set `Y` in `G`. -/
def relDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (Y : Finset V) : ℕ :=
  #(G.neighborFinset v ∩ Y)

/-- Definitional expansion of `relDegree`. -/
theorem relDegree_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (Y : Finset V) :
    relDegree G v Y = #(G.neighborFinset v ∩ Y) := by rfl

/-- Filter characterization of `relDegree`. -/
theorem relDegree_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (Y : Finset V) :
    relDegree G v Y = #(Y.filter fun y ↦ G.Adj v y) := by
  rw [relDegree_def]
  congr 1
  ext y
  simp [and_comm]

/-- `relDegree G v Y` is at most `#Y`. -/
theorem relDegree_le_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (Y : Finset V) :
    relDegree G v Y ≤ #Y :=
  Finset.card_le_card Finset.inter_subset_right

/-- `relDegree G v Y` is at most `G.degree v`. -/
theorem relDegree_le_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) (Y : Finset V) :
    relDegree G v Y ≤ G.degree v := by
  rw [relDegree_def, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card Finset.inter_subset_left

/-- Double-counting symmetry of `relDegree` between two finite vertex sets `U` and `J`. -/
theorem sum_relDegree_comm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U J : Finset V) :
    ∑ u ∈ U, relDegree G u J = ∑ v ∈ J, relDegree G v U := by
  simp_rw [relDegree_eq_card_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : G.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm
    simp [h, h']

/-- Image of the `G`-neighbors of `v` outside `J` under a partial embedding
`f : {u : V // u ∉ J} ↪ R`. -/
def neighborImage {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (J : Finset V) (f : {u : V // u ∉ J} ↪ R) (v : V) : Finset R :=
  (Finset.univ.filter fun u : {u : V // u ∉ J} ↦ G.Adj v u.1).image f

/-- Definitional expansion of `neighborImage`. -/
theorem neighborImage_def {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V) (f : {u : V // u ∉ J} ↪ R) (v : V) :
    neighborImage G J f v =
      (Finset.univ.filter fun u : {u : V // u ∉ J} ↦ G.Adj v u.1).image f := by rfl

/-- Membership characterization of `neighborImage`. -/
@[simp, grind =]
theorem mem_neighborImage {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {J : Finset V} {f : {u : V // u ∉ J} ↪ R}
    {v : V} {r : R} :
    r ∈ neighborImage G J f v ↔ ∃ u : {u : V // u ∉ J}, G.Adj v u.1 ∧ f u = r := by
  simp [neighborImage]

/-- When `J` is an independent set and `v ∈ J`, `neighborImage G J f v` has cardinality
`G.degree v`. -/
theorem card_neighborImage_of_isIndepSet {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj] {J : Finset V} (hJ : G.IsIndepSet (J : Set V))
    (f : {u : V // u ∉ J} ↪ R) {v : V} (hv : v ∈ J) :
    #(neighborImage G J f v) = G.degree v := by
  rw [neighborImage_def, Finset.card_image_of_injective _ f.injective,
    ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    exact (G.mem_neighborFinset v u.1).mpr (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ heq
    exact Subtype.ext heq
  · intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hwJ : w ∉ J := fun hwmem ↦
      G.isIndepSet_iff.mp hJ hv hwmem (G.ne_of_adj hadj) hadj
    exact ⟨⟨w, hwJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- Evaluation of `starColorSum` on `neighborImage G J f v`. -/
theorem starColorSum_neighborImage {V R Γ : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid Γ]
    [DecidableEq R] (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (c : TopEdgeLabeling R Γ) (f : {u : V // u ∉ J} ↪ R) (y : R) (v : V) :
    starColorSum c y (neighborImage G J f v) =
      ∑ u ∈ Finset.univ.filter fun u : {u : V // u ∉ J} ↦ G.Adj v u.1, edgeColor c y (f u) := by
  rw [neighborImage_def, starColorSum_image c y (f.injective.injOn)]

end EdgeColoring

/-! ### Joint Neighborhoods -/

section JointNeighbors

/-- The finset of common neighbors in `H` of all vertices in `Y`. -/
def jointNeighborFinset {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (Y : Finset W) : Finset W :=
  Finset.univ.filter fun w ↦ ∀ y ∈ Y, H.Adj y w

/-- Definitional expansion of `jointNeighborFinset`. -/
theorem jointNeighborFinset_def {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Y : Finset W) :
    jointNeighborFinset H Y = Finset.univ.filter fun w ↦ ∀ y ∈ Y, H.Adj y w := by rfl

/-- Membership characterization of `jointNeighborFinset`. -/
@[simp, grind =]
theorem mem_jointNeighborFinset {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {Y : Finset W} {w : W} :
    w ∈ jointNeighborFinset H Y ↔ ∀ y ∈ Y, H.Adj y w := by
  simp [jointNeighborFinset]

/-- The joint neighborhood of the empty vertex set is `Finset.univ`. -/
@[simp]
theorem jointNeighborFinset_empty {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : jointNeighborFinset H ∅ = Finset.univ := by
  ext w; simp

/-- The joint neighborhood of a singleton `{y}` is `H.neighborFinset y`. -/
@[simp]
theorem jointNeighborFinset_singleton {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (y : W) : jointNeighborFinset H {y} = H.neighborFinset y := by
  ext w; simp

/-- Antitonicity of `jointNeighborFinset` under subset inclusion. -/
theorem jointNeighborFinset_anti {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {Y₁ Y₂ : Finset W} (h : Y₁ ⊆ Y₂) :
    jointNeighborFinset H Y₂ ⊆ jointNeighborFinset H Y₁ :=
  fun _ hw ↦ mem_jointNeighborFinset.mpr fun y hy ↦ mem_jointNeighborFinset.mp hw y (h hy)

/-- No vertex of `Y` lies in `jointNeighborFinset H Y`, by looplessness of `H`. -/
theorem notMem_jointNeighborFinset_of_mem {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {Y : Finset W} {y : W} (hy : y ∈ Y) :
    y ∉ jointNeighborFinset H Y :=
  fun hmem ↦ H.loopless.irrefl y (mem_jointNeighborFinset.mp hmem y hy)

/-- Every finset `Y` is disjoint from its joint neighborhood `jointNeighborFinset H Y`. -/
theorem disjoint_jointNeighborFinset {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Y : Finset W) : Disjoint Y (jointNeighborFinset H Y) :=
  Finset.disjoint_left.mpr fun _ hy ↦ notMem_jointNeighborFinset_of_mem H hy

/-- Upper bound `#(jointNeighborFinset H Y) ≤ Fintype.card W - #Y`. -/
theorem card_jointNeighborFinset_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (Y : Finset W) :
    #(jointNeighborFinset H Y) ≤ Fintype.card W - #Y := by
  classical
  have hle : #(Y ∪ jointNeighborFinset H Y) ≤ #(Finset.univ : Finset W) :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Finset.card_union_of_disjoint (disjoint_jointNeighborFinset H Y)] at hle
  omega

end JointNeighbors

/-! ### Forward Degeneracy Orderings and Non-Isolated Subgraphs -/

section ForwardDegeneracy

/-- A vertex ordering `ord : Fin n ≃ V` is a *forward `d`-degeneracy ordering* of `G` if
every vertex `ord i` has at most `d` neighbors `ord j` with `i < j`. -/
def IsForwardDegeneracyOrdering {V : Type*} (G : SimpleGraph V) (d : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d

/-- Definitional expansion of `IsForwardDegeneracyOrdering`. -/
theorem isForwardDegeneracyOrdering_def {V : Type*} (G : SimpleGraph V) (d : ℕ) {n : ℕ}
    (ord : Fin n ≃ V) :
    IsForwardDegeneracyOrdering G d ord =
      ∀ i : Fin n,
        ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d := by rfl

/-- Logical characterization of `IsForwardDegeneracyOrdering`. -/
@[simp, grind =]
theorem isForwardDegeneracyOrdering_iff {V : Type*} {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} :
    IsForwardDegeneracyOrdering G d ord ↔
      ∀ i : Fin n,
        ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard ≤ d := by rfl

/-- The finset of indices `j > i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def forwardNeighborFinset {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ i < j ∧ G.Adj (ord i) (ord j)

/-- Definitional expansion of `forwardNeighborFinset`. -/
theorem forwardNeighborFinset_def {V : Type*} {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    forwardNeighborFinset G ord i =
      Finset.univ.filter fun j ↦ i < j ∧ G.Adj (ord i) (ord j) := by rfl

/-- Membership characterization of `forwardNeighborFinset`. -/
@[simp, grind =]
theorem mem_forwardNeighborFinset {V : Type*} {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ forwardNeighborFinset G ord i ↔ i < j ∧ G.Adj (ord i) (ord j) := by
  simp [forwardNeighborFinset]

/-- The cardinality of `forwardNeighborFinset G ord i` equals the `Set.ncard` of forward
neighbors. -/
theorem card_forwardNeighborFinset_eq_ncard {V : Type*} {n : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ord : Fin n ≃ V) (i : Fin n) :
    #(forwardNeighborFinset G ord i) =
      ({j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} : Set (Fin n)).ncard := by
  have hcoe : (forwardNeighborFinset G ord i : Set (Fin n)) =
      {j : Fin n | i < j ∧ G.Adj (ord i) (ord j)} := by
    ext j; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Characterization of `IsForwardDegeneracyOrdering` via `forwardNeighborFinset`. -/
theorem isForwardDegeneracyOrdering_iff_card_forwardNeighborFinset_le {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    IsForwardDegeneracyOrdering G d ord ↔
      ∀ i : Fin n, #(forwardNeighborFinset G ord i) ≤ d := by
  simp only [isForwardDegeneracyOrdering_iff, card_forwardNeighborFinset_eq_ncard]

/-- Reversing an ordering via `Fin.revPerm` exchanges forward and earlier degeneracy orderings. -/
theorem isForwardDegeneracyOrdering_revPerm_iff {V : Type*} {G : SimpleGraph V} {d n : ℕ}
    {ord : Fin n ≃ V} :
    IsForwardDegeneracyOrdering G d (Fin.revPerm.trans ord) ↔
      G.IsDegeneracyOrdering d ord := by
  rw [isForwardDegeneracyOrdering_iff, isDegeneracyOrdering_iff]
  constructor
  · intro h i
    have himg : Fin.revPerm '' {j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} =
        {j : Fin n | i.rev < j ∧ G.Adj ((Fin.revPerm.trans ord) i.rev)
          ((Fin.revPerm.trans ord) j)} := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq, Equiv.trans_apply, Fin.revPerm_apply,
        Fin.rev_rev]
      constructor
      · rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
        exact ⟨Fin.rev_lt_rev.mpr hklt, by simpa using hkadj.symm⟩
      · rintro ⟨hjlt, hjadj⟩
        exact ⟨j.rev, ⟨by simpa using Fin.rev_lt_rev.mpr hjlt, hjadj.symm⟩, Fin.rev_rev j⟩
    rw [← Set.ncard_image_of_injective _ Fin.revPerm.injective, himg]
    exact h i.rev
  · intro h i
    have himg : Fin.revPerm ''
        {j : Fin n | i < j ∧ G.Adj ((Fin.revPerm.trans ord) i)
          ((Fin.revPerm.trans ord) j)} =
        {j : Fin n | j < i.rev ∧ G.Adj (ord j) (ord i.rev)} := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq, Equiv.trans_apply, Fin.revPerm_apply]
      constructor
      · rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
        exact ⟨Fin.rev_lt_rev.mpr hklt, hkadj.symm⟩
      · rintro ⟨hjlt, hjadj⟩
        exact ⟨j.rev, ⟨by simpa using Fin.rev_lt_rev.mpr hjlt, by simpa using hjadj.symm⟩,
          Fin.rev_rev j⟩
    rw [← Set.ncard_image_of_injective _ Fin.revPerm.injective, himg]
    exact h i.rev

/-- Every `d`-degenerate graph admits a forward `d`-degeneracy ordering indexed by
`Fin (Nat.card V)`. -/
theorem exists_forwardDegeneracyOrdering {V : Type*} {G : SimpleGraph V}
    {d : ℕ} (hG : G.IsDegenerate d) :
    ∃ ord : Fin (Nat.card V) ≃ V, IsForwardDegeneracyOrdering G d ord := by
  obtain ⟨ord, hord⟩ := isDegenerate_iff.mp hG
  exact ⟨Fin.revPerm.trans ord, isForwardDegeneracyOrdering_revPerm_iff.mpr hord⟩

/-- Every finite `d`-degenerate graph admits a forward `d`-degeneracy ordering indexed by
`Fin (Fintype.card V)`. -/
theorem exists_forwardDegeneracyOrdering_fintype {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.IsDegenerate d) :
    ∃ ord : Fin (Fintype.card V) ≃ V, IsForwardDegeneracyOrdering G d ord := by
  obtain ⟨ord, hord⟩ := exists_forwardDegeneracyOrdering hG
  have hcard : Fintype.card V = Nat.card V := Fintype.card_eq_nat_card
  let e : Fin (Fintype.card V) ≃ V := (Fin.castOrderIso hcard).toEquiv.trans ord
  refine ⟨e, fun i ↦ ?_⟩
  have himg : (Fin.castOrderIso hcard).symm ''
      {j : Fin (Nat.card V) |
        Fin.castOrderIso hcard i < j ∧ G.Adj (ord (Fin.castOrderIso hcard i)) (ord j)} =
      {j : Fin (Fintype.card V) | i < j ∧ G.Adj (e i) (e j)} := by
    ext j
    constructor
    · rintro ⟨k, ⟨hklt, hkadj⟩, rfl⟩
      exact ⟨(Fin.castOrderIso hcard).lt_iff_lt.mp (by simpa using hklt), by simpa [e] using hkadj⟩
    · rintro ⟨hjlt, hjadj⟩
      exact ⟨Fin.castOrderIso hcard j,
        ⟨(Fin.castOrderIso hcard).lt_iff_lt.mpr hjlt, by simpa [e] using hjadj⟩, by simp⟩
  rw [← himg, Set.ncard_image_of_injective _ (Fin.castOrderIso hcard).symm.injective]
  exact hord (Fin.castOrderIso hcard i)

/-- Any finite induced subgraph of a `d`-degenerate graph is `d`-degenerate. -/
theorem isDegenerate_induce_finset {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (hG : G.IsDegenerate d) (S : Finset V) :
    (G.induce (S : Set V)).IsDegenerate d :=
  (hG.isSubgraphDegenerate.induce (S : Set V)).isDegenerate

/-- Restricting a finite graph to its non-isolated vertices `{v : V | 0 < G.degree v}` preserves
the number of edges. -/
theorem card_edgeFinset_nonisolated_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #((G.induce {v : V | 0 < G.degree v}).edgeFinset) = #G.edgeFinset := by
  refine G.card_edgeFinset_induce_of_support_subset fun v hv ↦ ?_
  obtain ⟨w, hw⟩ := hv
  exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩

end ForwardDegeneracy

end Papers.arxiv_2604_10864
