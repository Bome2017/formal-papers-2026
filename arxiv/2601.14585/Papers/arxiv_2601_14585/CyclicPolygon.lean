module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.CircleGeometry
public import Mathlib.Data.Sym.Sym2

/-!
# Cyclic Polygons, Star Polygons, Linkable Pairs, and Rotation Numbers

Foundational definitions and geometric-combinatorial theorems for cyclic polygons on the unit
circle `Circle`, following Section 1 of Tomoki Nakamigawa, *Star Decompositions of a Cyclic
Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon`, `CyclicPolygon.prev`, `CyclicPolygon.next`, `CyclicPolygon.openArc`,
  `CyclicPolygon.leftArc`, `CyclicPolygon.rightArc`, `CyclicPolygon.closedArc`,
  `CyclicPolygon.edgeLength`:
  cyclic polygons on `Circle` with indegree and outdegree `1` and strict anti-clockwise turns,
  arc intervals, and edge length.
- `CyclicPolygon.IsKStar`, `CyclicPolygon.IsStar`, `CyclicPolygon.EdgesSharePoint`,
  `CyclicPolygon.isStar_iff_forall_edgesSharePoint`:
  `k`-star polygons and characterization via pairwise point-sharing edges.
- `CyclicPolygon.IsLinkable`, `CyclicPolygon.isLinkable_iff_angle_split`,
  `CyclicPolygon.linkablePairs`, `CyclicPolygon.IsDiag`:
  linkable pairs, Euclidean angle-splitting characterization, and undirected diagonals.
- `CyclicPolygon.interiorAngle`, `CyclicPolygon.exteriorAngle`, `CyclicPolygon.rotationNumber`,
  `CyclicPolygon.two_pi_mul_rotationNumber_eq_sum_exteriorAngle`,
  `CyclicPolygon.two_mul_rotationNumber_lt_card`, `CyclicPolygon.IsKStar.rotationNumber_eq`:
  exterior angles, the positive integer rotation number, and star rotation numbers.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 1):
  - Cyclic polygons, $v^-$, $v^+$, $\llparenthesis uv \rrparenthesis$,
    $\llbracket uv \rrparenthesis$, $\llparenthesis uv \rrbracket$, $\llbracket uv \rrbracket$,
    edge length:
    `CyclicPolygon`, `CyclicPolygon.prev`, `CyclicPolygon.next`, `CyclicPolygon.openArc`,
    `CyclicPolygon.leftArc`, `CyclicPolygon.rightArc`, `CyclicPolygon.closedArc`,
    `CyclicPolygon.edgeLength`.
  - $k$-star polygon, sharing a common point, Remark on stars:
    `CyclicPolygon.IsKStar`, `CyclicPolygon.IsStar`, `CyclicPolygon.EdgesSharePoint`,
    `CyclicPolygon.isStar_iff_forall_edgesSharePoint`.
  - Linkable pairs and diagonals:
    `CyclicPolygon.IsLinkable`, `CyclicPolygon.isLinkable_iff_angle_split`,
    `CyclicPolygon.linkablePairs`, `CyclicPolygon.IsDiag`.
  - Exterior angle and rotation number $r(P)$:
    `CyclicPolygon.interiorAngle`, `CyclicPolygon.exteriorAngle`,
    `CyclicPolygon.rotationNumber`,
    `CyclicPolygon.two_pi_mul_rotationNumber_eq_sum_exteriorAngle`.

## Formalization notes

None.
-/

@[expose] public section

open Real Set
open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2601_14585

/-! ### 1. Cyclic Polygons, Arc Intervals, Edge Lengths, and Neighbors -/

/-- A cyclic polygon `P(V, E)` whose vertices `V` lie on the unit circle `Circle`, such that every
vertex has indegree `1` and outdegree `1` in `E`, and every pair of adjacent edges `uv, vw ∈ E`
has `u, v, w` in strict anti-clockwise order. -/
@[ext]
structure CyclicPolygon where
  /-- The finite nonempty set of vertices on `Circle`. -/
  vertices : Finset Circle
  /-- The set of directed edges `uv` between vertices of `P`. -/
  edges : Finset (Circle × Circle)
  /-- A cyclic polygon has at least one vertex. -/
  nonempty : vertices.Nonempty
  /-- All edge endpoints belong to `vertices`. -/
  edges_subset : ∀ e ∈ edges, e.1 ∈ vertices ∧ e.2 ∈ vertices
  /-- Every vertex has unique in-neighbor (indegree `1`). -/
  indeg_eq_one : ∀ v ∈ vertices, ∃! u, (u, v) ∈ edges
  /-- Every vertex has unique out-neighbor (outdegree `1`). -/
  outdeg_eq_one : ∀ v ∈ vertices, ∃! w, (v, w) ∈ edges
  /-- Adjacent directed edges turn strictly anti-clockwise along `Circle`. -/
  anticlockwise : ∀ u v w : Circle, (u, v) ∈ edges → (v, w) ∈ edges →
    Circle.IsStrictCyclicTriple u v w

namespace CyclicPolygon

section ArcAndNeighbors

/-- The open counterclockwise arc `⸨uv⸩` of vertices `x ∈ V` with `IsStrictCyclicTriple u x v`. -/
noncomputable def openArc (V : Finset Circle) (u v : Circle) : Finset Circle := by
  classical
  exact V.filter (fun x ↦ Circle.IsStrictCyclicTriple u x v)

/-- Characterization of membership in `CyclicPolygon.openArc`. -/
@[simp, grind =]
lemma mem_openArc_iff {V : Finset Circle} {u v x : Circle} :
    x ∈ openArc V u v ↔ x ∈ V ∧ Circle.IsStrictCyclicTriple u x v := by
  classical
  change x ∈ V.filter (fun x ↦ Circle.IsStrictCyclicTriple u x v) ↔ _
  simp

/-- The half-open arc `⟦uv⸩ := ⸨uv⸩ ∪ {u}`. -/
noncomputable def leftArc (V : Finset Circle) (u v : Circle) : Finset Circle := by
  classical
  exact insert u (openArc V u v)

/-- The half-open arc `⸨uv⟧ := ⸨uv⸩ ∪ {v}`. -/
noncomputable def rightArc (V : Finset Circle) (u v : Circle) : Finset Circle := by
  classical
  exact insert v (openArc V u v)

/-- The closed arc `⟦uv⟧ := ⸨uv⸩ ∪ {u, v}`. -/
noncomputable def closedArc (V : Finset Circle) (u v : Circle) : Finset Circle := by
  classical
  exact insert u (insert v (openArc V u v))

@[simp, grind =]
lemma mem_leftArc_iff {V : Finset Circle} {u v x : Circle} :
    x ∈ leftArc V u v ↔ x = u ∨ (x ∈ V ∧ Circle.IsStrictCyclicTriple u x v) := by
  classical
  change x ∈ insert u (openArc V u v) ↔ _
  simp

@[simp, grind =]
lemma mem_rightArc_iff {V : Finset Circle} {u v x : Circle} :
    x ∈ rightArc V u v ↔ x = v ∨ (x ∈ V ∧ Circle.IsStrictCyclicTriple u x v) := by
  classical
  change x ∈ insert v (openArc V u v) ↔ _
  simp

@[simp, grind =]
lemma mem_closedArc_iff {V : Finset Circle} {u v x : Circle} :
    x ∈ closedArc V u v ↔ x = u ∨ x = v ∨ (x ∈ V ∧ Circle.IsStrictCyclicTriple u x v) := by
  classical
  change x ∈ insert u (insert v (openArc V u v)) ↔ _
  simp

lemma openArc_subset (V : Finset Circle) (u v : Circle) : openArc V u v ⊆ V :=
  fun _ hx ↦ (mem_openArc_iff.mp hx).1

lemma rightArc_subset {V : Finset Circle} {u v : Circle} (hv : v ∈ V) :
    rightArc V u v ⊆ V := by
  intro x hx
  rcases mem_rightArc_iff.mp hx with rfl | ⟨hxV, _⟩
  · exact hv
  · exact hxV

lemma leftArc_subset {V : Finset Circle} {u v : Circle} (hu : u ∈ V) :
    leftArc V u v ⊆ V := by
  intro x hx
  rcases mem_leftArc_iff.mp hx with rfl | ⟨hxV, _⟩
  · exact hu
  · exact hxV

lemma closedArc_subset {V : Finset Circle} {u v : Circle} (hu : u ∈ V) (hv : v ∈ V) :
    closedArc V u v ⊆ V := by
  intro x hx
  rcases mem_closedArc_iff.mp hx with rfl | rfl | ⟨hxV, _⟩
  · exact hu
  · exact hv
  · exact hxV

lemma openArc_disjoint_openArc (V : Finset Circle) (u v : Circle) :
    Disjoint (openArc V u v) (openArc V v u) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_openArc_iff] at hx1 hx2
  exact hx1.2.asymm hx2.2

lemma card_openArc_add_card_openArc {V : Finset Circle} {u v : Circle}
    (hu : u ∈ V) (hv : v ∈ V) (huv : u ≠ v) :
    (openArc V u v).card + (openArc V v u).card + 2 = V.card := by
  classical
  have hun : openArc V u v ∪ openArc V v u = (V.erase u).erase v := by
    ext x
    simp only [Finset.mem_union, mem_openArc_iff, Finset.mem_erase]
    constructor
    · rintro (⟨hxV, h⟩ | ⟨hxV, h⟩)
      · exact ⟨h.ne_two_three, h.ne_one_two.symm, hxV⟩
      · exact ⟨h.ne_one_two.symm, h.ne_two_three, hxV⟩
    · rintro ⟨hxv, hxu, hxV⟩
      rcases Circle.isStrictCyclicTriple_or_swap_of_ne hxu.symm hxv huv.symm with h | h
      · exact Or.inl ⟨hxV, h⟩
      · exact Or.inr ⟨hxV, h.rotate⟩
  have hc := Finset.card_union_of_disjoint (openArc_disjoint_openArc V u v)
  rw [hun, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
    Finset.card_erase_of_mem hu] at hc
  have hle2 : 2 ≤ V.card := by
    have : ({u, v} : Finset Circle).card ≤ V.card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
    rwa [Finset.card_pair huv] at this
  omega

/-- The length of a directed edge `uv` with respect to vertex set `V` is `|⸨uv⟧|`. -/
noncomputable def edgeLength (V : Finset Circle) (u v : Circle) : ℕ :=
  (rightArc V u v).card

/-- Definitional equation for `CyclicPolygon.edgeLength`. -/
lemma edgeLength_def (V : Finset Circle) (u v : Circle) :
    edgeLength V u v = (rightArc V u v).card := rfl

lemma edgeLength_eq_openArc_add_one {V : Finset Circle} {u v : Circle} :
    edgeLength V u v = (openArc V u v).card + 1 := by
  classical
  have hvnot : v ∉ openArc V u v := by
    simp only [mem_openArc_iff, not_and]
    exact fun _ h ↦ h.ne_two_three rfl
  have hcard : (rightArc V u v).card = (insert v (openArc V u v)).card :=
    congrArg Finset.card (by ext x; simp)
  rw [edgeLength_def, hcard, Finset.card_insert_of_notMem hvnot]

/-- The unique predecessor `v⁻` of `v` in `P` (totalized to `v` off `P.vertices`). -/
noncomputable def prev (P : CyclicPolygon) (v : Circle) : Circle := by
  classical
  exact if hv : v ∈ P.vertices then (P.indeg_eq_one v hv).exists.choose else v

/-- The unique successor `v⁺` of `v` in `P` (totalized to `v` off `P.vertices`). -/
noncomputable def next (P : CyclicPolygon) (v : Circle) : Circle := by
  classical
  exact if hv : v ∈ P.vertices then (P.outdeg_eq_one v hv).exists.choose else v

lemma prev_edge_mem (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    (P.prev v, v) ∈ P.edges := by
  dsimp only [prev]
  split_ifs
  exact (P.indeg_eq_one v hv).exists.choose_spec

lemma next_edge_mem (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    (v, P.next v) ∈ P.edges := by
  dsimp only [next]
  split_ifs
  exact (P.outdeg_eq_one v hv).exists.choose_spec

@[simp]
lemma prev_mem (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.prev v ∈ P.vertices :=
  (P.edges_subset _ (P.prev_edge_mem hv)).1

@[simp]
lemma next_mem (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.next v ∈ P.vertices :=
  (P.edges_subset _ (P.next_edge_mem hv)).2

lemma eq_prev_of_edge_mem {P : CyclicPolygon} {u v : Circle} (huv : (u, v) ∈ P.edges) :
    u = P.prev v :=
  (P.indeg_eq_one v (P.edges_subset _ huv).2).unique huv
    (P.prev_edge_mem (P.edges_subset _ huv).2)

lemma eq_next_of_edge_mem {P : CyclicPolygon} {u v : Circle} (huv : (u, v) ∈ P.edges) :
    v = P.next u :=
  (P.outdeg_eq_one u (P.edges_subset _ huv).1).unique huv
    (P.next_edge_mem (P.edges_subset _ huv).1)

@[simp]
lemma next_prev (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.next (P.prev v) = v :=
  (eq_next_of_edge_mem (P.prev_edge_mem hv)).symm

@[simp]
lemma prev_next (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.prev (P.next v) = v :=
  (eq_prev_of_edge_mem (P.next_edge_mem hv)).symm

lemma edge_mem_iff_eq_next {P : CyclicPolygon} {u v : Circle} :
    (u, v) ∈ P.edges ↔ u ∈ P.vertices ∧ v = P.next u :=
  ⟨fun h ↦ ⟨(P.edges_subset _ h).1, eq_next_of_edge_mem h⟩,
   fun ⟨hu, hv⟩ ↦ hv ▸ P.next_edge_mem hu⟩

lemma edge_mem_iff_eq_prev {P : CyclicPolygon} {u v : Circle} :
    (u, v) ∈ P.edges ↔ v ∈ P.vertices ∧ u = P.prev v :=
  ⟨fun h ↦ ⟨(P.edges_subset _ h).2, eq_prev_of_edge_mem h⟩,
   fun ⟨hv, hu⟩ ↦ hu ▸ P.prev_edge_mem hv⟩

lemma prev_vertex_next_isStrictCyclicTriple (P : CyclicPolygon) {v : Circle}
    (hv : v ∈ P.vertices) : Circle.IsStrictCyclicTriple (P.prev v) v (P.next v) :=
  P.anticlockwise _ _ _ (P.prev_edge_mem hv) (P.next_edge_mem hv)

lemma prev_ne (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) : P.prev v ≠ v :=
  (P.prev_vertex_next_isStrictCyclicTriple hv).ne_one_two

lemma next_ne (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) : v ≠ P.next v :=
  (P.prev_vertex_next_isStrictCyclicTriple hv).ne_two_three

lemma prev_ne_next (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) : P.prev v ≠ P.next v :=
  (P.prev_vertex_next_isStrictCyclicTriple hv).ne_three_one.symm

lemma ne_of_edge_mem {P : CyclicPolygon} {u v : Circle} (huv : (u, v) ∈ P.edges) : u ≠ v := by
  have hu : u ∈ P.vertices := (P.edges_subset _ huv).1
  have hv : v = P.next u := eq_next_of_edge_mem huv
  subst hv
  exact P.next_ne hu

lemma rev_not_edge_mem {P : CyclicPolygon} {u v : Circle} (huv : (u, v) ∈ P.edges) :
    (v, u) ∉ P.edges :=
  fun hvu ↦ (P.anticlockwise u v u huv hvu).ne_three_one rfl

lemma next_injOn (P : CyclicPolygon) : Set.InjOn P.next P.vertices := by
  intro u hu w hw h
  have := congrArg P.prev h
  simpa [P.prev_next hu, P.prev_next hw] using this

lemma prev_injOn (P : CyclicPolygon) : Set.InjOn P.prev P.vertices := by
  intro u hu w hw h
  have := congrArg P.next h
  simpa [P.next_prev hu, P.next_prev hw] using this

lemma card_edges_eq (P : CyclicPolygon) : P.edges.card = P.vertices.card := by
  classical
  have hinj : ∀ u ∈ P.vertices, ∀ w ∈ P.vertices, (u, P.next u) = (w, P.next w) → u = w :=
    fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1
  have himg : P.vertices.image (fun v ↦ (v, P.next v)) = P.edges := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, edge_mem_iff_eq_next]
    constructor
    · rintro ⟨w, hw, h⟩
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      exact ⟨hw, rfl⟩
    · rintro ⟨hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  rw [← himg, Finset.card_image_of_injOn hinj]

lemma three_le_card_vertices (P : CyclicPolygon) : 3 ≤ P.vertices.card := by
  classical
  obtain ⟨v, hv⟩ := P.nonempty
  have htr := P.prev_vertex_next_isStrictCyclicTriple hv
  have hsub : ({P.prev v, v, P.next v} : Finset Circle) ⊆ P.vertices :=
    Finset.insert_subset_iff.mpr ⟨P.prev_mem hv,
      Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr (P.next_mem hv)⟩⟩
  have hc : ({P.prev v, v, P.next v} : Finset Circle).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair htr.ne_two_three]
    simp [htr.ne_one_two, htr.ne_three_one.symm]
  exact hc ▸ Finset.card_le_card hsub

end ArcAndNeighbors

/-! ### 2. `k`-Star Polygons and Point-Sharing Edge Characterization -/

section StarPolygons

/-- A cyclic polygon `P` is a `k`-star polygon (`k > 0`) if it has `2k + 1` vertices and every edge
of `P` has length `k` (`|⸨uv⟧| = k`). -/
def IsKStar (P : CyclicPolygon) (k : ℕ) : Prop :=
  0 < k ∧ P.vertices.card = 2 * k + 1 ∧ ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k

/-- Definitional equation for `CyclicPolygon.IsKStar`. -/
lemma isKStar_def (P : CyclicPolygon) (k : ℕ) :
    P.IsKStar k = (0 < k ∧ P.vertices.card = 2 * k + 1 ∧
      ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k) := rfl

/-- Characterization of `CyclicPolygon.IsKStar`. -/
@[simp, grind =]
lemma isKStar_iff {P : CyclicPolygon} {k : ℕ} :
    P.IsKStar k ↔ 0 < k ∧ P.vertices.card = 2 * k + 1 ∧
      ∀ e ∈ P.edges, edgeLength P.vertices e.1 e.2 = k := Iff.rfl

/-- A cyclic polygon `P` is a *star* if it is a `k`-star for some positive integer `k`. -/
def IsStar (P : CyclicPolygon) : Prop :=
  ∃ k : ℕ, P.IsKStar k

/-- Definitional equation for `CyclicPolygon.IsStar`. -/
lemma isStar_def (P : CyclicPolygon) : P.IsStar = ∃ k : ℕ, P.IsKStar k := rfl

lemma isStar_iff {P : CyclicPolygon} : P.IsStar ↔ ∃ k : ℕ, P.IsKStar k := Iff.rfl

lemma IsStar.unique_k {P : CyclicPolygon} {k₁ k₂ : ℕ} (h₁ : P.IsKStar k₁) (h₂ : P.IsKStar k₂) :
    k₁ = k₂ := by
  have h1 := h₁.2.1
  have h2 := h₂.2.1
  omega

lemma IsStar.card_vertices_odd {P : CyclicPolygon} (hS : P.IsStar) : Odd P.vertices.card := by
  obtain ⟨k, _, hcard, _⟩ := hS
  exact ⟨k, hcard⟩

/-- Two directed edges `e` and `f` on `Circle` *share a common point* if they share an endpoint or
their chords intersect strictly within the circle. -/
def EdgesSharePoint (e f : Circle × Circle) : Prop :=
  e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨ Circle.Separates e.1 e.2 f.1 f.2

/-- Definitional equation for `CyclicPolygon.EdgesSharePoint`. -/
lemma edgesSharePoint_def (e f : Circle × Circle) :
    EdgesSharePoint e f =
      (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨ Circle.Separates e.1 e.2 f.1 f.2) := rfl

lemma edgesSharePoint_symm {e f : Circle × Circle} (h : EdgesSharePoint e f) :
    EdgesSharePoint f e := by
  rcases h with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr (Or.inr (Or.inl h1.symm))
  · exact Or.inr (Or.inl h1.symm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Circle.separates_comm _ _ _ _).mp h1))))

/-- Geometric equivalence for `EdgesSharePoint` on distinct-endpoint chords: two edges share a
common point if and only if they share an endpoint or their open chords in `ℂ` intersect. -/
theorem edgesSharePoint_iff_geometric {e f : Circle × Circle} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    EdgesSharePoint e f ↔
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨
        (openSegment ℝ (e.1 : ℂ) (e.2 : ℂ) ∩ openSegment ℝ (f.1 : ℂ) (f.2 : ℂ)).Nonempty := by
  by_cases hshare : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2
  · simp only [EdgesSharePoint]; tauto
  · push Not at hshare
    rcases hshare with ⟨h11, h12, h21, h22⟩
    simp only [EdgesSharePoint, h11, h12, h21, h22, false_or]
    exact Circle.separates_iff_openSegment_inter_nonempty he hf h11 h12 h21 h22

/-- If four points `p₁, p₂, p₃, p₄` lie in strict cyclic order around `Circle` and edge `e` links
closed arcs `⟦p₂ p₃⟧` to `⟦p₄ p₁⟧` while edge `f` links `⟦p₁ p₂⟧` to `⟦p₃ p₄⟧`, then `e` and `f`
share a common point. -/
theorem edgesSharePoint_of_mem_closedArc_alternating {V : Finset Circle} {p₁ p₂ p₃ p₄ : Circle}
    (h123 : Circle.IsStrictCyclicTriple p₁ p₂ p₃)
    (h134 : Circle.IsStrictCyclicTriple p₁ p₃ p₄)
    {a b c d : Circle}
    (ha : a ∈ closedArc V p₂ p₃) (hb : b ∈ closedArc V p₄ p₁)
    (hc : c ∈ closedArc V p₁ p₂) (hd : d ∈ closedArc V p₃ p₄) :
    EdgesSharePoint (a, b) (c, d) := by
  by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
  · simp only [EdgesSharePoint]; tauto
  push Not at hshare
  rcases hshare with ⟨hac, had, hbc, hbd⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  have h12_pos : 0 < Circle.angleDiff p₁ p₂ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h123).1
  have h23 : Circle.angleDiff p₁ p₂ < Circle.angleDiff p₁ p₃ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h123).2
  have h34 : Circle.angleDiff p₁ p₃ < Circle.angleDiff p₁ p₄ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h134).2
  have hca_le : Circle.angleDiff p₁ c ≤ Circle.angleDiff p₁ p₂ := by
    rcases mem_closedArc_iff.mp hc with hcp₁ | hcp₂ | ⟨_, hc'⟩
    · rw [hcp₁, Circle.angleDiff_self']; exact h12_pos.le
    · rw [hcp₂]
    · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hc').2).le
  have ha_ge_le : Circle.angleDiff p₁ p₂ ≤ Circle.angleDiff p₁ a ∧
      Circle.angleDiff p₁ a ≤ Circle.angleDiff p₁ p₃ := by
    rcases mem_closedArc_iff.mp ha with hap₂ | hap₃ | ⟨_, ha'⟩
    · rw [hap₂]; exact ⟨le_rfl, h23.le⟩
    · rw [hap₃]; exact ⟨h23.le, le_rfl⟩
    · have h := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h23).mp ha'
      exact ⟨h.1.le, h.2.le⟩
  have hd_ge_le : Circle.angleDiff p₁ p₃ ≤ Circle.angleDiff p₁ d ∧
      Circle.angleDiff p₁ d ≤ Circle.angleDiff p₁ p₄ := by
    rcases mem_closedArc_iff.mp hd with hdp₃ | hdp₄ | ⟨_, hd'⟩
    · rw [hdp₃]; exact ⟨le_rfl, h34.le⟩
    · rw [hdp₄]; exact ⟨h34.le, le_rfl⟩
    · have h := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h34).mp hd'
      exact ⟨h.1.le, h.2.le⟩
  have hca_lt : Circle.angleDiff p₁ c < Circle.angleDiff p₁ a :=
    lt_of_le_of_ne (hca_le.trans ha_ge_le.1) (Circle.angleDiff_ne_of_ne hac.symm)
  have had_lt : Circle.angleDiff p₁ a < Circle.angleDiff p₁ d :=
    lt_of_le_of_ne (ha_ge_le.2.trans hd_ge_le.1) (Circle.angleDiff_ne_of_ne had)
  rcases mem_closedArc_iff.mp hb with hbp₄ | hbp₁ | ⟨_, hb'⟩
  · rw [hbp₄] at hbd ⊢
    have hdb_lt : Circle.angleDiff p₁ d < Circle.angleDiff p₁ p₄ :=
      lt_of_le_of_ne hd_ge_le.2 (Circle.angleDiff_ne_of_ne hbd.symm)
    exact (Circle.separates_comm c d a p₄).mp
      (Circle.separates_of_angleDiff_lt hca_lt had_lt hdb_lt)
  · rw [hbp₁] at hbc ⊢
    have hbc_lt : Circle.angleDiff p₁ p₁ < Circle.angleDiff p₁ c := by
      rw [Circle.angleDiff_self']
      exact Circle.angleDiff_pos hbc
    exact (Circle.separates_swap_left a p₁ c d).mp
      (Circle.separates_of_angleDiff_lt hbc_lt hca_lt had_lt)
  · have h4b : Circle.angleDiff p₁ p₄ < Circle.angleDiff p₁ b :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hb'.rotate.rotate).2
    have hdb_lt : Circle.angleDiff p₁ d < Circle.angleDiff p₁ b := hd_ge_le.2.trans_lt h4b
    exact (Circle.separates_comm c d a b).mp
      (Circle.separates_of_angleDiff_lt hca_lt had_lt hdb_lt)

/-- In any `k`-star `P`, every vertex `v` has `v⁺` and `v⁻` adjacent around `P.vertices`, i.e.,
the open arc `⸨v⁺ v⁻⸩` contains no vertex of `P`. -/
theorem IsKStar.openArc_next_prev_eq_empty {P : CyclicPolygon} {k : ℕ} (hS : P.IsKStar k)
    {v : Circle} (hv : v ∈ P.vertices) :
    openArc P.vertices (P.next v) (P.prev v) = ∅ := by
  classical
  have htr := P.prev_vertex_next_isStrictCyclicTriple hv
  have hlen1 := hS.2.2 (P.prev v, v) (P.prev_edge_mem hv)
  have hlen2 := hS.2.2 (v, P.next v) (P.next_edge_mem hv)
  rw [edgeLength_eq_openArc_add_one] at hlen1
  rw [edgeLength_eq_openArc_add_one] at hlen2
  dsimp only at hlen1 hlen2
  have h1 : (openArc P.vertices (P.prev v) v).card = k - 1 := by omega
  have h2 : (openArc P.vertices v (P.next v)).card = k - 1 := by omega
  have hsum := card_openArc_add_card_openArc (P.next_mem hv) (P.prev_mem hv) htr.ne_three_one
  rw [hS.2.1] at hsum
  have hsub : openArc P.vertices (P.prev v) v ∪ openArc P.vertices v (P.next v) ∪ {v} ⊆
      openArc P.vertices (P.prev v) (P.next v) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, mem_openArc_iff] at hx ⊢
    rcases hx with (⟨hxV, hx⟩ | ⟨hxV, hx⟩) | rfl
    · exact ⟨hxV, hx.trans htr⟩
    · exact ⟨hxV, (htr.rotate.rotate.trans hx.rotate.rotate).rotate⟩
    · exact ⟨hv, htr⟩
  have hdisj1 : Disjoint (openArc P.vertices (P.prev v) v) (openArc P.vertices v (P.next v)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_openArc_iff] at hx1 hx2
    have hxp : Circle.IsStrictCyclicTriple v (P.next v) x :=
      htr.rotate.trans hx1.2.rotate.rotate
    exact hxp.asymm hx2.2.rotate
  have hdisj2 :
      Disjoint (openArc P.vertices (P.prev v) v ∪ openArc P.vertices v (P.next v)) {v} := by
    rw [Finset.disjoint_right]
    rintro x hx
    rw [Finset.mem_singleton.mp hx, Finset.mem_union, mem_openArc_iff, mem_openArc_iff]
    rintro (⟨_, h1'⟩ | ⟨_, h2'⟩)
    · exact h1'.ne_two_three rfl
    · exact h2'.ne_one_two rfl
  have hcard_le : (k - 1) + (k - 1) + 1 ≤ (openArc P.vertices (P.prev v) (P.next v)).card := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_singleton, h1, h2] at hc
    exact hc
  have hkpos : 1 ≤ k := hS.1
  have hprev_next_ge : 2 * k - 1 ≤ (openArc P.vertices (P.prev v) (P.next v)).card := by omega
  have hnp_zero : (openArc P.vertices (P.next v) (P.prev v)).card = 0 := by omega
  exact Finset.card_eq_zero.mp hnp_zero

private lemma not_both_in_arc_of_isKStar {P : CyclicPolygon} {k : ℕ} (hS : P.IsKStar k)
    {p q : Circle} (harc_card : (openArc P.vertices p q).card ≤ k)
    {a b : Circle} (ha : a ∈ P.vertices) (hb : b ∈ P.vertices) (hab : a ≠ b)
    (he_arc : (openArc P.vertices a b).card = k - 1)
    (ha_in : a ∈ openArc P.vertices p q) (hb_in : b ∈ openArc P.vertices p q) : False := by
  classical
  have hkpos : 1 ≤ k := hS.1
  have hsum_ab := card_openArc_add_card_openArc ha hb hab
  rw [hS.2.1, he_arc] at hsum_ab
  have hp_ab : Circle.angleDiff p a < Circle.angleDiff p q ∧
      Circle.angleDiff p b < Circle.angleDiff p q := by
    rw [mem_openArc_iff, Circle.isStrictCyclicTriple_iff_angleDiff_lt] at ha_in hb_in
    exact ⟨ha_in.2.2, hb_in.2.2⟩
  have ha_pos : 0 < Circle.angleDiff p a :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp ha_in).2).1
  have hb_pos : 0 < Circle.angleDiff p b :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp hb_in).2).1
  have hne_ab : Circle.angleDiff p a ≠ Circle.angleDiff p b := Circle.angleDiff_ne_of_ne hab
  rcases lt_or_gt_of_ne hne_ab with hab_lt | hba_lt
  · have hsub : insert a (insert b (openArc P.vertices a b)) ⊆ openArc P.vertices p q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha_in
      rcases Finset.mem_insert.mp hx1 with rfl | hx_ab
      · exact hb_in
      · rw [mem_openArc_iff] at hx_ab ⊢
        have hx_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hab_lt).mp hx_ab.2
        exact ⟨hx_ab.1, (Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
          ⟨ha_pos.trans hx_ang.1, hx_ang.2.trans hp_ab.2⟩⟩
    have ha_not : a ∉ openArc P.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hb_not : b ∉ openArc P.vertices a b := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_two_three rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
      Finset.card_insert_of_notMem hb_not, he_arc] at hc
    omega
  · have hsub : insert a (insert b (openArc P.vertices b a)) ⊆ openArc P.vertices p q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ha_in
      rcases Finset.mem_insert.mp hx1 with rfl | hx_ba
      · exact hb_in
      · rw [mem_openArc_iff] at hx_ba ⊢
        have hx_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hba_lt).mp hx_ba.2
        exact ⟨hx_ba.1, (Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
          ⟨hb_pos.trans hx_ang.1, hx_ang.2.trans hp_ab.1⟩⟩
    have ha_not : a ∉ openArc P.vertices b a := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_two_three rfl
    have hb_not : b ∉ openArc P.vertices b a := by
      simp only [mem_openArc_iff, not_and]; exact fun _ h ↦ h.ne_one_two rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hab, ha_not]),
      Finset.card_insert_of_notMem hb_not] at hc
    omega

/-- Any two edges of a `k`-star polygon share a common point. -/
theorem IsKStar.edgesSharePoint {P : CyclicPolygon} {k : ℕ} (hS : P.IsKStar k)
    {e f : Circle × Circle} (he : e ∈ P.edges) (hf : f ∈ P.edges) :
    EdgesSharePoint e f := by
  by_cases hshare : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2
  · simp only [EdgesSharePoint]; tauto
  push Not at hshare
  rcases hshare with ⟨h11, h12, h21, h22⟩
  refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
  have he1 : e.1 ∈ P.vertices := (P.edges_subset _ he).1
  have he2 : e.2 ∈ P.vertices := (P.edges_subset _ he).2
  have hf1 : f.1 ∈ P.vertices := (P.edges_subset _ hf).1
  have hf2 : f.2 ∈ P.vertices := (P.edges_subset _ hf).2
  have hene : e.1 ≠ e.2 := P.ne_of_edge_mem he
  have hfne : f.1 ≠ f.2 := P.ne_of_edge_mem hf
  have hke := hS.2.2 e he
  have hkf := hS.2.2 f hf
  rw [edgeLength_eq_openArc_add_one] at hke
  rw [edgeLength_eq_openArc_add_one] at hkf
  have hoe : (openArc P.vertices e.1 e.2).card = k - 1 := by omega
  have hoo : (openArc P.vertices e.2 e.1).card ≤ k := by
    have hsum := card_openArc_add_card_openArc he1 he2 hene
    rw [hS.2.1, hoe] at hsum; omega
  have hof : (openArc P.vertices f.1 f.2).card = k - 1 := by omega
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne hene h21 h11.symm with hf1_vu | hf1_uv <;>
  rcases Circle.isStrictCyclicTriple_or_swap_of_ne hene h22 h12.symm with hf2_vu | hf2_uv
  · exact (not_both_in_arc_of_isKStar hS hoo hf1 hf2 hfne hof
      (mem_openArc_iff.mpr ⟨hf1, hf1_vu.rotate⟩)
      (mem_openArc_iff.mpr ⟨hf2, hf2_vu.rotate⟩)).elim
  · exact Circle.separates_iff.mpr (Or.inr ⟨hf2_uv, hf1_vu.rotate⟩)
  · exact Circle.separates_iff.mpr (Or.inl ⟨hf1_uv, hf2_vu.rotate⟩)
  · exact (not_both_in_arc_of_isKStar hS (by omega : (openArc P.vertices e.1 e.2).card ≤ k)
      hf1 hf2 hfne hof
      (mem_openArc_iff.mpr ⟨hf1, hf1_uv⟩)
      (mem_openArc_iff.mpr ⟨hf2, hf2_uv⟩)).elim

/-- **Remark (Section 1)**: A cyclic polygon `P` is a star if and only if any two edges of `P`
share a common point (either a common endpoint or an interior intersection). -/
theorem isStar_iff_forall_edgesSharePoint {P : CyclicPolygon} :
    P.IsStar ↔ ∀ e ∈ P.edges, ∀ f ∈ P.edges, EdgesSharePoint e f := by
  classical
  constructor
  · rintro ⟨k, hS⟩ _ he _ hf
    exact hS.edgesSharePoint he hf
  · intro hall
    have hedge_len : ∀ u v : Circle, (u, v) ∈ P.edges →
        P.vertices.card = 2 * edgeLength P.vertices u v + 1 ∧ 0 < edgeLength P.vertices u v := by
      intro u v huv
      have hu : u ∈ P.vertices := (P.edges_subset _ huv).1
      have hv : v ∈ P.vertices := (P.edges_subset _ huv).2
      have huv_ne : u ≠ v := P.ne_of_edge_mem huv
      have hv_eq : v = P.next u := eq_next_of_edge_mem huv
      have hu_eq : u = P.prev v := eq_prev_of_edge_mem huv
      have hmap : ∀ x ∈ rightArc P.vertices u v, P.next x ∈ openArc P.vertices v u := by
        intro x hx
        rcases mem_rightArc_iff.mp hx with rfl | ⟨hxV, hx_tr⟩
        · have htr := P.prev_vertex_next_isStrictCyclicTriple hv
          rw [← hu_eq] at htr
          exact mem_openArc_iff.mpr ⟨P.next_mem hv, htr.rotate⟩
        · have hshare := hall (u, v) huv (x, P.next x) (P.next_edge_mem hxV)
          have hxu : x ≠ u := hx_tr.ne_one_two.symm
          have hxv : x ≠ v := hx_tr.ne_two_three
          have hnxu : P.next x ≠ u := by
            intro h
            have hpx : x = P.prev u := by rw [← h, P.prev_next hxV]
            have htr := P.prev_vertex_next_isStrictCyclicTriple hu
            rw [← hv_eq, ← hpx] at htr
            exact hx_tr.asymm htr.rotate.rotate
          have hnxv : P.next x ≠ v := by
            intro h
            have hpx : x = P.prev v := by rw [← h, P.prev_next hxV]
            exact hxu (hpx.trans hu_eq.symm)
          rcases hshare with h | h | h | h | hsep
          · exact absurd h.symm hxu
          · exact absurd h.symm hnxu
          · exact absurd h.symm hxv
          · exact absurd h.symm hnxv
          · rcases Circle.separates_iff.mp hsep with ⟨_, hvnu⟩ | ⟨_, hvnx⟩
            · exact mem_openArc_iff.mpr ⟨P.next_mem hxV, hvnu⟩
            · exact (hx_tr.asymm hvnx).elim
      have hinj : ∀ x₁ ∈ rightArc P.vertices u v, ∀ x₂ ∈ rightArc P.vertices u v,
          P.next x₁ = P.next x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂
        exact P.next_injOn (rightArc_subset hv hx₁) (rightArc_subset hv hx₂)
      have hsurj : ∀ y ∈ openArc P.vertices v u,
          ∃ x ∈ rightArc P.vertices u v, P.next x = y := by
        intro y hy
        obtain ⟨hyV, hy_tr⟩ := mem_openArc_iff.mp hy
        refine ⟨P.prev y, ?_, P.next_prev hyV⟩
        by_cases hpyv : P.prev y = v
        · exact mem_rightArc_iff.mpr (Or.inl hpyv)
        · refine mem_rightArc_iff.mpr (Or.inr ⟨P.prev_mem hyV, ?_⟩)
          have hshare := hall (u, v) huv (P.prev y, y) (P.prev_edge_mem hyV)
          have hyu : y ≠ u := hy_tr.ne_two_three
          have hyv : y ≠ v := hy_tr.ne_one_two.symm
          have hpyu : P.prev y ≠ u := by
            intro h
            have hny : y = P.next u := by rw [← h, P.next_prev hyV]
            exact hyv (hny.trans hv_eq.symm)
          rcases hshare with h | h | h | h | hsep
          · exact absurd h.symm hpyu
          · exact absurd h.symm hyu
          · exact absurd h.symm hpyv
          · exact absurd h.symm hyv
          · rcases Circle.separates_iff.mp hsep with ⟨hupy, _⟩ | ⟨huyv, _⟩
            · exact hupy
            · exact (hy_tr.asymm huyv).elim
      have hcard_eq : (rightArc P.vertices u v).card = (openArc P.vertices v u).card :=
        Finset.card_bij (fun x _ ↦ P.next x) hmap hinj
          (fun y hy ↦ let ⟨x, hx, h⟩ := hsurj y hy; ⟨x, hx, h⟩)
      have hsum := card_openArc_add_card_openArc hu hv huv_ne
      rw [← edgeLength_def, edgeLength_eq_openArc_add_one] at hcard_eq
      rw [edgeLength_eq_openArc_add_one]
      omega
    obtain ⟨v₀, hv₀⟩ := P.nonempty
    set k := edgeLength P.vertices v₀ (P.next v₀)
    obtain ⟨hk_card, hk_pos⟩ := hedge_len v₀ (P.next v₀) (P.next_edge_mem hv₀)
    refine ⟨k, hk_pos, hk_card, ?_⟩
    rintro ⟨u, v⟩ huv
    obtain ⟨hc, _⟩ := hedge_len u v huv
    dsimp only
    omega

end StarPolygons

/-! ### 3. Linkable Pairs, Diagonals, Exterior Angles, and Rotation Numbers -/

section LinkableAndRotation

/-- A pair of vertices `(u, v)` of a cyclic polygon `P` is *linkable* if `u, v ∈ P.vertices`,
`v` lies strictly inside `⸨u⁺ u⁻⸩`, and `u` lies strictly inside `⸨v⁺ v⁻⸩`. -/
def IsLinkable (P : CyclicPolygon) (u v : Circle) : Prop :=
  u ∈ P.vertices ∧ v ∈ P.vertices ∧
    Circle.IsStrictCyclicTriple (P.next u) v (P.prev u) ∧
    Circle.IsStrictCyclicTriple (P.next v) u (P.prev v)

/-- Definitional equation for `CyclicPolygon.IsLinkable`. -/
lemma isLinkable_def (P : CyclicPolygon) (u v : Circle) :
    P.IsLinkable u v = (u ∈ P.vertices ∧ v ∈ P.vertices ∧
      Circle.IsStrictCyclicTriple (P.next u) v (P.prev u) ∧
      Circle.IsStrictCyclicTriple (P.next v) u (P.prev v)) := rfl

@[simp, grind =]
lemma isLinkable_iff {P : CyclicPolygon} {u v : Circle} :
    P.IsLinkable u v ↔ u ∈ P.vertices ∧ v ∈ P.vertices ∧
      Circle.IsStrictCyclicTriple (P.next u) v (P.prev u) ∧
      Circle.IsStrictCyclicTriple (P.next v) u (P.prev v) := Iff.rfl

lemma IsLinkable.symm {P : CyclicPolygon} {u v : Circle} (h : P.IsLinkable u v) :
    P.IsLinkable v u :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma isLinkable_comm {P : CyclicPolygon} {u v : Circle} :
    P.IsLinkable u v ↔ P.IsLinkable v u :=
  ⟨IsLinkable.symm, IsLinkable.symm⟩

lemma IsLinkable.ne {P : CyclicPolygon} {u v : Circle} (h : P.IsLinkable u v) : u ≠ v := by
  intro heq
  subst heq
  exact (P.prev_vertex_next_isStrictCyclicTriple h.1).asymm h.2.2.1

lemma IsLinkable.not_edge_mem {P : CyclicPolygon} {u v : Circle} (h : P.IsLinkable u v) :
    (u, v) ∉ P.edges := by
  intro huv
  have hv : v = P.next u := eq_next_of_edge_mem huv
  exact h.2.2.1.ne_one_two hv.symm

lemma IsLinkable.not_rev_edge_mem {P : CyclicPolygon} {u v : Circle} (h : P.IsLinkable u v) :
    (v, u) ∉ P.edges :=
  h.symm.not_edge_mem

private lemma isStrictCyclicTriple_next_prev_iff_angle_split {P : CyclicPolygon}
    {u v : Circle} (hu : u ∈ P.vertices) :
    Circle.IsStrictCyclicTriple (P.next u) v (P.prev u) ↔
      u ≠ v ∧
        (∠ (P.prev u : ℂ) (u : ℂ) (v : ℂ) + ∠ (v : ℂ) (u : ℂ) (P.next u : ℂ) =
            ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) ∧
          ∠ (P.prev u : ℂ) (u : ℂ) (v : ℂ) < ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) ∧
          ∠ (v : ℂ) (u : ℂ) (P.next u : ℂ) < ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ)) := by
  have htr := P.prev_vertex_next_isStrictCyclicTriple hu
  have htr_lt : 0 < Circle.angleDiff u (P.next u) ∧
      Circle.angleDiff u (P.next u) < Circle.angleDiff u (P.prev u) :=
    Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate
  have hnp_lt : Circle.angleDiff u (P.next u) < Circle.angleDiff u (P.prev u) := htr_lt.2
  have hmain_ang : ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) =
      Circle.angleDiff (P.next u) (P.prev u) / 2 :=
    Circle.euclideanAngle_eq_angleDiff_div_two htr
  constructor
  · intro hv
    have huv : u ≠ v := by
      intro h
      subst h
      exact htr.asymm hv
    have hmem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hnp_lt).mp hv
    have htr1 : Circle.IsStrictCyclicTriple (P.prev u) u v :=
      ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
        ⟨htr_lt.1.trans hmem.1, hmem.2⟩).rotate.rotate
    have htr2 : Circle.IsStrictCyclicTriple v u (P.next u) :=
      ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
        ⟨htr_lt.1, hmem.1⟩).rotate.rotate
    have ha1 := Circle.euclideanAngle_eq_angleDiff_div_two htr1
    have ha2 := Circle.euclideanAngle_eq_angleDiff_div_two htr2
    have hadd := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp hv).2.2.2
    have hpos1 : 0 < Circle.angleDiff v (P.prev u) := Circle.angleDiff_pos hv.ne_two_three
    have hpos2 : 0 < Circle.angleDiff (P.next u) v := Circle.angleDiff_pos hv.ne_one_two
    rw [ha1, ha2, hmain_ang]
    refine ⟨huv, by linarith, by linarith, by linarith⟩
  · rintro ⟨huv, hsum, hlt1, hlt2⟩
    rw [Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hnp_lt]
    have hv_pos : 0 < Circle.angleDiff u v := Circle.angleDiff_pos huv
    have hvp : Circle.angleDiff u v ≠ Circle.angleDiff u (P.prev u) := by
      intro heq
      have hveq : v = P.prev u := by
        by_contra hne
        exact Circle.angleDiff_ne_of_ne hne heq
      rw [hveq] at hlt2
      have h0 : ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) <
          ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) := hlt2
      exact (lt_irrefl _ h0)
    have hvn : Circle.angleDiff u v ≠ Circle.angleDiff u (P.next u) := by
      intro heq
      have hveq : v = P.next u := by
        by_contra hne
        exact Circle.angleDiff_ne_of_ne hne heq
      rw [hveq] at hlt1
      have h0 : ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) <
          ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) := hlt1
      exact (lt_irrefl _ h0)
    have hgt_n : Circle.angleDiff u (P.next u) < Circle.angleDiff u v := by
      by_contra hle
      have hlt : Circle.angleDiff u v < Circle.angleDiff u (P.next u) :=
        lt_of_le_of_ne (not_lt.mp hle) hvn
      have htr1 : Circle.IsStrictCyclicTriple (P.prev u) u v :=
        ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
          ⟨hv_pos, hlt.trans hnp_lt⟩).rotate.rotate
      have ha1 := Circle.euclideanAngle_eq_angleDiff_div_two htr1
      have heq1 : Circle.angleDiff v (P.prev u) =
          Circle.angleDiff u (P.prev u) - Circle.angleDiff u v :=
        Circle.angleDiff_eq_sub_of_le (hlt.trans hnp_lt).le
      have heq0 : Circle.angleDiff (P.next u) (P.prev u) =
          Circle.angleDiff u (P.prev u) - Circle.angleDiff u (P.next u) :=
        Circle.angleDiff_eq_sub_of_le hnp_lt.le
      linarith
    have hlt_p : Circle.angleDiff u v < Circle.angleDiff u (P.prev u) := by
      by_contra hle
      have hlt : Circle.angleDiff u (P.prev u) < Circle.angleDiff u v :=
        lt_of_le_of_ne (not_lt.mp hle) hvp.symm
      have htr2 : Circle.IsStrictCyclicTriple v u (P.next u) :=
        ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr
          ⟨htr_lt.1, hnp_lt.trans hlt⟩).rotate.rotate
      have ha2 := Circle.euclideanAngle_eq_angleDiff_div_two htr2
      have heq2 : Circle.angleDiff (P.next u) v =
          Circle.angleDiff u v - Circle.angleDiff u (P.next u) :=
        Circle.angleDiff_eq_sub_of_le (hnp_lt.trans hlt).le
      have heq0 : Circle.angleDiff (P.next u) (P.prev u) =
          Circle.angleDiff u (P.prev u) - Circle.angleDiff u (P.next u) :=
        Circle.angleDiff_eq_sub_of_le hnp_lt.le
      linarith
    exact ⟨hgt_n, hlt_p⟩

/-- **Geometric characterization of linkable pairs (Section 1)**: vertices `u, v ∈ P.vertices`
form a linkable pair if and only if `u ≠ v` and the chord `uv` splits both `∠ u⁻ u u⁺` and
`∠ v⁻ v v⁺` into pairs of strictly smaller positive angles. -/
theorem isLinkable_iff_angle_split {P : CyclicPolygon} {u v : Circle}
    (hu : u ∈ P.vertices) (hv : v ∈ P.vertices) :
    P.IsLinkable u v ↔ u ≠ v ∧
      (∠ (P.prev u : ℂ) (u : ℂ) (v : ℂ) + ∠ (v : ℂ) (u : ℂ) (P.next u : ℂ) =
          ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) ∧
        ∠ (P.prev u : ℂ) (u : ℂ) (v : ℂ) < ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ) ∧
        ∠ (v : ℂ) (u : ℂ) (P.next u : ℂ) < ∠ (P.prev u : ℂ) (u : ℂ) (P.next u : ℂ)) ∧
      (∠ (P.prev v : ℂ) (v : ℂ) (u : ℂ) + ∠ (u : ℂ) (v : ℂ) (P.next v : ℂ) =
          ∠ (P.prev v : ℂ) (v : ℂ) (P.next v : ℂ) ∧
        ∠ (P.prev v : ℂ) (v : ℂ) (u : ℂ) < ∠ (P.prev v : ℂ) (v : ℂ) (P.next v : ℂ) ∧
        ∠ (u : ℂ) (v : ℂ) (P.next v : ℂ) < ∠ (P.prev v : ℂ) (v : ℂ) (P.next v : ℂ)) := by
  rw [isLinkable_iff, isStrictCyclicTriple_next_prev_iff_angle_split hu,
    isStrictCyclicTriple_next_prev_iff_angle_split hv]
  constructor
  · rintro ⟨_, _, ⟨huv, ha⟩, ⟨_, hb⟩⟩
    exact ⟨huv, ha, hb⟩
  · rintro ⟨huv, ha, hb⟩
    exact ⟨hu, hv, ⟨huv, ha⟩, ⟨huv.symm, hb⟩⟩

/-- An undirected pair `d : Sym2 Circle` is a *diagonal* of `P` if `d = s(u, v)` for a linkable
pair `(u, v)`. -/
def IsDiag (P : CyclicPolygon) (d : Sym2 Circle) : Prop :=
  ∃ u v : Circle, d = s(u, v) ∧ P.IsLinkable u v

/-- Definitional equation for `CyclicPolygon.IsDiag`. -/
lemma isDiag_def (P : CyclicPolygon) (d : Sym2 Circle) :
    P.IsDiag d = ∃ u v : Circle, d = s(u, v) ∧ P.IsLinkable u v := rfl

@[simp, grind =]
lemma isDiag_mk_iff {P : CyclicPolygon} {u v : Circle} :
    P.IsDiag s(u, v) ↔ P.IsLinkable u v := by
  constructor
  · rintro ⟨a, b, h, hab⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · intro h
    exact ⟨u, v, rfl, h⟩

lemma IsDiag.not_diag {P : CyclicPolygon} {d : Sym2 Circle} (h : P.IsDiag d) : ¬ d.IsDiag := by
  obtain ⟨u, v, rfl, huv⟩ := h
  simpa using huv.ne

/-- The finite set of all diagonals (undirected linkable pairs) of a cyclic polygon `P`. -/
noncomputable def linkablePairs (P : CyclicPolygon) : Finset (Sym2 Circle) := by
  classical
  exact ((P.vertices.product P.vertices).image (fun p ↦ s(p.1, p.2))).filter
    (fun d ↦ P.IsDiag d)

@[simp, grind =]
lemma mem_linkablePairs_iff {P : CyclicPolygon} {d : Sym2 Circle} :
    d ∈ P.linkablePairs ↔ P.IsDiag d := by
  classical
  change d ∈ (((P.vertices.product P.vertices).image (fun p ↦ s(p.1, p.2))).filter
    (fun d ↦ P.IsDiag d)) ↔ P.IsDiag d
  rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hd ↦ ⟨?_, hd⟩⟩
  obtain ⟨u, v, rfl, huv⟩ := hd
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huv.1, huv.2.1⟩, rfl⟩

lemma IsStar.not_isLinkable {P : CyclicPolygon} (hS : P.IsStar) (u v : Circle) :
    ¬ P.IsLinkable u v := by
  obtain ⟨k, hk⟩ := hS
  intro huv
  have hmem : v ∈ openArc P.vertices (P.next u) (P.prev u) :=
    mem_openArc_iff.mpr ⟨huv.2.1, huv.2.2.1⟩
  rw [hk.openArc_next_prev_eq_empty huv.1] at hmem
  simp at hmem

lemma IsStar.linkablePairs_eq_empty {P : CyclicPolygon} (hS : P.IsStar) :
    P.linkablePairs = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨u, v, rfl, huv⟩ := mem_linkablePairs_iff.mp hd
  exact hS.not_isLinkable u v huv

/-- The interior Euclidean angle `∠ v⁻ v v⁺` at a vertex `v` of `P`. -/
noncomputable def interiorAngle (P : CyclicPolygon) (v : Circle) : ℝ :=
  ∠ (P.prev v : ℂ) (v : ℂ) (P.next v : ℂ)

/-- Definitional equation for `CyclicPolygon.interiorAngle`. -/
lemma interiorAngle_def (P : CyclicPolygon) (v : Circle) :
    P.interiorAngle v = ∠ (P.prev v : ℂ) (v : ℂ) (P.next v : ℂ) := rfl

lemma interiorAngle_eq_angleDiff_div_two (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.interiorAngle v = Circle.angleDiff (P.next v) (P.prev v) / 2 :=
  Circle.euclideanAngle_eq_angleDiff_div_two (P.prev_vertex_next_isStrictCyclicTriple hv)

lemma interiorAngle_pos (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    0 < P.interiorAngle v := by
  rw [P.interiorAngle_eq_angleDiff_div_two hv]
  exact half_pos (Circle.angleDiff_pos (P.prev_ne_next hv).symm)

lemma interiorAngle_lt_pi (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.interiorAngle v < Real.pi := by
  rw [P.interiorAngle_eq_angleDiff_div_two hv]
  have hlt := Circle.angleDiff_lt_two_pi (P.next v) (P.prev v)
  linarith

/-- The exterior angle `π - ∠ v⁻ v v⁺` at a vertex `v` of `P`. -/
noncomputable def exteriorAngle (P : CyclicPolygon) (v : Circle) : ℝ :=
  Real.pi - P.interiorAngle v

/-- Definitional equation for `CyclicPolygon.exteriorAngle`. -/
lemma exteriorAngle_def (P : CyclicPolygon) (v : Circle) :
    P.exteriorAngle v = Real.pi - P.interiorAngle v := rfl

lemma exteriorAngle_eq_angleDiff_div_two (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    P.exteriorAngle v = Circle.angleDiff (P.prev v) (P.next v) / 2 := by
  rw [exteriorAngle_def, P.interiorAngle_eq_angleDiff_div_two hv]
  have hsum := Circle.angleDiff_add_angleDiff (P.prev_ne_next hv)
  linarith

lemma exteriorAngle_pos (P : CyclicPolygon) {v : Circle} (hv : v ∈ P.vertices) :
    0 < P.exteriorAngle v :=
  sub_pos.mpr (P.interiorAngle_lt_pi hv)

lemma sum_exteriorAngle_eq_sum_angleDiff_next (P : CyclicPolygon) :
    ∑ v ∈ P.vertices, P.exteriorAngle v = ∑ v ∈ P.vertices, Circle.angleDiff v (P.next v) := by
  have hsplit : ∀ v ∈ P.vertices,
      P.exteriorAngle v =
        (Circle.angleDiff (P.prev v) v + Circle.angleDiff v (P.next v)) / 2 := by
    intro v hv
    rw [P.exteriorAngle_eq_angleDiff_div_two hv]
    have hadd := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp
      (P.prev_vertex_next_isStrictCyclicTriple hv)).2.2.2
    rw [hadd]
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
  have hprev : ∑ v ∈ P.vertices, Circle.angleDiff (P.prev v) v =
      ∑ v ∈ P.vertices, Circle.angleDiff v (P.next v) := by
    refine Finset.sum_nbij' P.prev P.next ?_ ?_ ?_ ?_ ?_
    · exact fun v hv ↦ P.prev_mem hv
    · exact fun v hv ↦ P.next_mem hv
    · exact fun v hv ↦ P.next_prev hv
    · exact fun v hv ↦ P.prev_next hv
    · intro v hv
      rw [P.next_prev hv]
  rw [hprev]
  ring

/-- The sum of exterior angles of a cyclic polygon `P` equals `2π * r` for a unique positive
integer `r`. -/
theorem exists_unique_pos_nat_sum_exteriorAngle (P : CyclicPolygon) :
    ∃! r : ℕ, 0 < r ∧ ∑ v ∈ P.vertices, P.exteriorAngle v = 2 * Real.pi * r := by
  have hexp_prod :
      Circle.exp (∑ v ∈ P.vertices, Circle.angleDiff v (P.next v)) = 1 := by
    have hexp_sum : ∀ (S : Finset Circle) (f : Circle → ℝ),
        Circle.exp (∑ x ∈ S, f x) = ∏ x ∈ S, Circle.exp (f x) := by
      intro S f
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]
    rw [hexp_sum]
    have hterm : ∀ v ∈ P.vertices, Circle.exp (Circle.angleDiff v (P.next v)) = P.next v * v⁻¹ := by
      intro v _
      calc
        Circle.exp (Circle.angleDiff v (P.next v))
            = (Circle.exp (Circle.angleDiff v (P.next v)) * v) * v⁻¹ :=
              (mul_inv_cancel_right _ _).symm
        _ = P.next v * v⁻¹ := by rw [Circle.exp_angleDiff_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hprod_next : ∏ v ∈ P.vertices, P.next v = ∏ v ∈ P.vertices, v := by
      refine Finset.prod_nbij' P.next P.prev ?_ ?_ ?_ ?_ ?_
      · exact fun v hv ↦ P.next_mem hv
      · exact fun v hv ↦ P.prev_mem hv
      · exact fun v hv ↦ P.prev_next hv
      · exact fun v hv ↦ P.next_prev hv
      · exact fun _ _ ↦ rfl
    rw [hprod_next, Finset.prod_inv_distrib, mul_inv_cancel]
  obtain ⟨r_int, hr_eq⟩ := Circle.exp_eq_one.mp hexp_prod
  have hsum_pos : 0 < ∑ v ∈ P.vertices, Circle.angleDiff v (P.next v) := by
    obtain ⟨v₀, hv₀⟩ := P.nonempty
    refine Finset.sum_pos' ?_ ⟨v₀, hv₀, Circle.angleDiff_pos (P.next_ne hv₀)⟩
    exact fun v _ ↦ Circle.angleDiff_nonneg v (P.next v)
  have hr_pos : 0 < r_int := by
    by_contra hle
    have hle0 : (r_int : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle
    have hnonpos : (r_int : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 (by positivity)
    linarith
  set r : ℕ := r_int.toNat
  have hr_nat : (r : ℤ) = r_int := Int.toNat_of_nonneg hr_pos.le
  refine ⟨r, ⟨by omega, ?_⟩, ?_⟩
  · rw [P.sum_exteriorAngle_eq_sum_angleDiff_next, hr_eq, ← hr_nat]
    push_cast
    ring
  · rintro r' ⟨_, hr'⟩
    have hsum_eq : (2 * Real.pi * r' : ℝ) = 2 * Real.pi * r := by
      rw [← hr', P.sum_exteriorAngle_eq_sum_angleDiff_next, hr_eq, ← hr_nat]
      push_cast
      ring
    have hreal : (r' : ℝ) = r := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      linarith [mul_left_cancel₀ h2pi (by linarith : 2 * Real.pi * (r' : ℝ) = 2 * Real.pi * r)]
    exact_mod_cast hreal

/-- The rotation number `r(P)` of a cyclic polygon `P`, defined as the unique positive integer
such that the sum of the exterior angles of `P` equals `2π * r(P)`. -/
noncomputable def rotationNumber (P : CyclicPolygon) : ℕ :=
  P.exists_unique_pos_nat_sum_exteriorAngle.exists.choose

lemma rotationNumber_pos (P : CyclicPolygon) : 0 < P.rotationNumber :=
  P.exists_unique_pos_nat_sum_exteriorAngle.exists.choose_spec.1

lemma two_pi_mul_rotationNumber_eq_sum_exteriorAngle (P : CyclicPolygon) :
    2 * Real.pi * P.rotationNumber = ∑ v ∈ P.vertices, P.exteriorAngle v :=
  P.exists_unique_pos_nat_sum_exteriorAngle.exists.choose_spec.2.symm

lemma rotationNumber_eq_of_sum_exteriorAngle {P : CyclicPolygon} {r : ℕ} (hr : 0 < r)
    (hsum : ∑ v ∈ P.vertices, P.exteriorAngle v = 2 * Real.pi * r) :
    P.rotationNumber = r :=
  (P.exists_unique_pos_nat_sum_exteriorAngle.unique ⟨P.rotationNumber_pos,
    P.two_pi_mul_rotationNumber_eq_sum_exteriorAngle.symm⟩ ⟨hr, hsum⟩)

lemma sum_interiorAngle_eq (P : CyclicPolygon) :
    ∑ v ∈ P.vertices, P.interiorAngle v =
      Real.pi * ((P.vertices.card : ℝ) - 2 * P.rotationNumber) := by
  have hsum_ext : ∑ v ∈ P.vertices, P.exteriorAngle v =
      (P.vertices.card : ℝ) * Real.pi - ∑ v ∈ P.vertices, P.interiorAngle v := by
    simp only [exteriorAngle_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hrot := P.two_pi_mul_rotationNumber_eq_sum_exteriorAngle
  linarith

lemma two_mul_rotationNumber_lt_card (P : CyclicPolygon) :
    2 * P.rotationNumber < P.vertices.card := by
  obtain ⟨v₀, hv₀⟩ := P.nonempty
  have hpos : 0 < ∑ v ∈ P.vertices, P.interiorAngle v :=
    Finset.sum_pos' (fun v hv ↦ (P.interiorAngle_pos hv).le) ⟨v₀, hv₀, P.interiorAngle_pos hv₀⟩
  rw [P.sum_interiorAngle_eq] at hpos
  have hdiff : (0 : ℝ) < (P.vertices.card : ℝ) - 2 * P.rotationNumber :=
    pos_of_mul_pos_right hpos Real.pi_pos.le
  have hlt : (2 * P.rotationNumber : ℝ) < P.vertices.card := by linarith
  exact_mod_cast hlt

/-- Every `k`-star polygon has internal angle sum equal to `π`. -/
theorem IsKStar.sum_interiorAngle_eq_pi {P : CyclicPolygon} {k : ℕ} (hS : P.IsKStar k) :
    ∑ v ∈ P.vertices, P.interiorAngle v = Real.pi := by
  classical
  have hsum_int : ∑ v ∈ P.vertices, P.interiorAngle v =
      (∑ v ∈ P.vertices, Circle.angleDiff (P.next v) (P.prev v)) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v hv ↦ P.interiorAngle_eq_angleDiff_div_two hv
  let σ : Circle → Circle := fun y ↦ P.prev (P.prev y)
  let σInv : Circle → Circle := fun y ↦ P.next (P.next y)
  have hσ_mem : ∀ y ∈ P.vertices, σ y ∈ P.vertices := fun y hy ↦ P.prev_mem (P.prev_mem hy)
  have hσInv_mem : ∀ y ∈ P.vertices, σInv y ∈ P.vertices := fun y hy ↦ P.next_mem (P.next_mem hy)
  have hσ_left : ∀ y ∈ P.vertices, σInv (σ y) = y := fun y hy ↦ by
    dsimp only [σ, σInv]; rw [P.next_prev (P.prev_mem hy), P.next_prev hy]
  have hσ_right : ∀ y ∈ P.vertices, σ (σInv y) = y := fun y hy ↦ by
    dsimp only [σ, σInv]; rw [P.prev_next (P.next_mem hy), P.prev_next hy]
  have hσ_ne : ∀ y ∈ P.vertices, y ≠ σ y := by
    intro y hy h
    have h1 : P.next y = P.next (P.prev (P.prev y)) := congrArg P.next h
    rw [P.next_prev (P.prev_mem hy)] at h1
    exact (P.prev_ne_next hy) h1.symm
  have hσ_empty : ∀ y ∈ P.vertices, openArc P.vertices y (σ y) = ∅ := by
    intro y hy
    have hpy := P.prev_mem hy
    have he := hS.openArc_next_prev_eq_empty hpy
    rw [P.next_prev hy] at he
    exact he
  have hreidx : ∑ v ∈ P.vertices, Circle.angleDiff (P.next v) (P.prev v) =
      ∑ y ∈ P.vertices, Circle.angleDiff y (σ y) := by
    refine Finset.sum_nbij' P.next P.prev ?_ ?_ ?_ ?_ ?_
    · exact fun v hv ↦ P.next_mem hv
    · exact fun y hy ↦ P.prev_mem hy
    · exact fun v hv ↦ P.prev_next hv
    · exact fun y hy ↦ P.next_prev hy
    · intro v hv
      dsimp only [σ]
      rw [P.prev_next hv]
  obtain ⟨y₀, hy₀⟩ := P.nonempty
  set yLast := σInv y₀
  have hyLast_mem : yLast ∈ P.vertices := hσInv_mem y₀ hy₀
  have hσ_last : σ yLast = y₀ := hσ_right y₀ hy₀
  have hyLast_ne : yLast ≠ y₀ := by
    intro heq
    apply hσ_ne y₀ hy₀
    calc
      y₀ = σ yLast := hσ_last.symm
      _ = σ y₀ := congrArg σ heq
  have hstep : ∀ y ∈ P.vertices.erase yLast,
      Circle.angleDiff y (σ y) = Circle.angleDiff y₀ (σ y) - Circle.angleDiff y₀ y := by
    intro y hy
    have hyV : y ∈ P.vertices := (Finset.mem_erase.mp hy).2
    have hyl : y ≠ yLast := (Finset.mem_erase.mp hy).1
    rcases eq_or_ne y y₀ with rfl | hyy₀
    · rw [Circle.angleDiff_self', sub_zero]
    · have hσy_ne_y₀ : σ y ≠ y₀ := by
        intro h
        apply hyl
        have h1 := congrArg σInv h
        rw [hσ_left y hyV] at h1
        exact h1
      have hnot : ¬ Circle.IsStrictCyclicTriple y y₀ (σ y) := by
        intro htr
        have hmem : y₀ ∈ openArc P.vertices y (σ y) := mem_openArc_iff.mpr ⟨hy₀, htr⟩
        rw [hσ_empty y hyV] at hmem
        simp at hmem
      rcases Circle.isStrictCyclicTriple_or_swap_of_ne hyy₀ hσy_ne_y₀.symm (hσ_ne y hyV).symm with
        htr | htr
      · exact (hnot htr).elim
      · have hadd := (Circle.isStrictCyclicTriple_iff_angleDiff_add.mp htr.rotate.rotate).2.2.2
        linarith
  have hsum_er : ∑ y ∈ P.vertices, Circle.angleDiff y (σ y) =
      (∑ y ∈ P.vertices.erase yLast, Circle.angleDiff y₀ (σ y) -
        ∑ y ∈ P.vertices.erase yLast, Circle.angleDiff y₀ y) +
      Circle.angleDiff yLast (σ yLast) := by
    rw [← Finset.sum_erase_add _ _ hyLast_mem, Finset.sum_congr rfl hstep,
      Finset.sum_sub_distrib]
  have hsum_σ : ∑ y ∈ P.vertices, Circle.angleDiff y₀ (σ y) =
      ∑ y ∈ P.vertices, Circle.angleDiff y₀ y :=
    Finset.sum_nbij' σ σInv hσ_mem hσInv_mem hσ_left hσ_right (fun _ _ ↦ rfl)
  have hsum_σ_er : ∑ y ∈ P.vertices.erase yLast, Circle.angleDiff y₀ (σ y) =
      ∑ y ∈ P.vertices, Circle.angleDiff y₀ y := by
    have h1 := Finset.sum_erase_add P.vertices (fun y ↦ Circle.angleDiff y₀ (σ y)) hyLast_mem
    rw [hσ_last, Circle.angleDiff_self', add_zero, hsum_σ] at h1
    exact h1
  have hsum_id_er : ∑ y ∈ P.vertices.erase yLast, Circle.angleDiff y₀ y +
      Circle.angleDiff y₀ yLast = ∑ y ∈ P.vertices, Circle.angleDiff y₀ y :=
    Finset.sum_erase_add P.vertices (fun y ↦ Circle.angleDiff y₀ y) hyLast_mem
  have hlast_add : Circle.angleDiff y₀ yLast + Circle.angleDiff yLast y₀ = 2 * Real.pi :=
    Circle.angleDiff_add_angleDiff hyLast_ne.symm
  rw [hsum_int, hreidx, hsum_er, hsum_σ_er, hσ_last]
  linarith

theorem IsKStar.rotationNumber_eq {P : CyclicPolygon} {k : ℕ} (hS : P.IsKStar k) :
    P.rotationNumber = k := by
  have h1 := P.sum_interiorAngle_eq
  have h2 := hS.sum_interiorAngle_eq_pi
  have h3 := hS.2.1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff : ((P.vertices.card : ℝ) - 2 * P.rotationNumber) = 1 := by
    apply mul_left_cancel₀ hpi
    linarith
  have hnat : P.vertices.card = 2 * P.rotationNumber + 1 := by
    have hcast : (P.vertices.card : ℝ) = (2 * P.rotationNumber + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast hcast
  omega

end LinkableAndRotation

end CyclicPolygon

end Papers.arxiv_2601_14585
