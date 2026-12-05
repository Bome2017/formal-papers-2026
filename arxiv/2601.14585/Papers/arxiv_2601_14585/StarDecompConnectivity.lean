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

public import Papers.arxiv_2601_14585.BorderStar

/-!
# Border-Star Removal and Flip-Graph Connectivity of Maximal Star Decompositions

Formalization of border-star removal `P \ S^*(P, v)` and Theorem `thm_star_decomposition` from
Tomoki Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`), proved
unconditionally under standard Lean axioms.

## Main declarations

- `CyclicPolygon.removeStarEdges`, `CyclicPolygon.removeStarVertices`,
  `CyclicPolygon.starBoundaryDiags`, `CyclicPolygon.removeStarPoly`:
  edge set, vertex set, boundary diagonals, and reduced cyclic polygon obtained by removing a
  border-star candidate `S` from `P`.
- `CyclicPolygon.isCycleEdges_removeStarEdges`, `CyclicPolygon.card_removeStarVertices_lt`:
  well-formedness and strict vertex-count decrease of the reduced cyclic polygon.
- `CyclicPolygon.IsStarDecomp.removeStar`, `CyclicPolygon.IsStarDecomp.liftRemoveStar`,
  `CyclicPolygon.IsMaximalStarDecomp.removeStar`,
  `CyclicPolygon.IsMaximalStarDecomp.liftRemoveStar`,
  `CyclicPolygon.DiagFlipReachable.liftRemoveStar`:
  restriction and lifting of star decompositions, maximal star decompositions, and diagonal-flip
  sequences across border-star removal.
- `CyclicPolygon.thm_star_decomposition`:
  any two maximal star decompositions of a common cyclic polygon can be transformed into each
  other by a finite sequence of maximal diagonal flips.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Sections 1 and 3):
  - Reduced polygon `P(V', E')` after removing `S^*(P, v)`:
    `CyclicPolygon.removeStarEdges`, `CyclicPolygon.removeStarVertices`,
    `CyclicPolygon.removeStarPoly`, `CyclicPolygon.isCycleEdges_removeStarEdges`,
    `CyclicPolygon.card_removeStarVertices_lt`.
  - Theorem \ref{thm_star_decomposition}: `CyclicPolygon.thm_star_decomposition`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section BorderStarRemovalDefs

/-- The directed edge set
`E' = (E(P) \ E(S)) ∪ {(y, x) | (x, y) ∈ E(S) \ E(P)}`
obtained by removing a star `S` from a cyclic polygon `P`. -/
noncomputable def removeStarEdges (P S : CyclicPolygon) : Finset (Circle × Circle) := by
  classical
  exact (P.edges \ S.edges) ∪ (S.edges \ P.edges).image Prod.swap

/-- Membership characterization for `CyclicPolygon.removeStarEdges`. -/
@[simp, grind =]
lemma mem_removeStarEdges_iff {P S : CyclicPolygon} {e : Circle × Circle} :
    e ∈ removeStarEdges P S ↔
      (e ∈ P.edges ∧ e ∉ S.edges) ∨ ((e.2, e.1) ∈ S.edges ∧ (e.2, e.1) ∉ P.edges) := by
  classical
  change e ∈ (P.edges \ S.edges) ∪ (S.edges \ P.edges).image Prod.swap ↔ _
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨a, b⟩, ⟨habS, habP⟩, hswap⟩
    have h1 : b = e.1 := (Prod.ext_iff.mp hswap).1
    have h2 : a = e.2 := (Prod.ext_iff.mp hswap).2
    exact ⟨h1 ▸ h2 ▸ habS, h1 ▸ h2 ▸ habP⟩
  · rintro ⟨hS, hP⟩
    exact ⟨(e.2, e.1), ⟨hS, hP⟩, Prod.ext rfl rfl⟩

/-- Definitional equation for `CyclicPolygon.removeStarEdges`. -/
lemma removeStarEdges_def (P S : CyclicPolygon) [DecidableEq (Circle × Circle)] :
    removeStarEdges P S = (P.edges \ S.edges) ∪ (S.edges \ P.edges).image Prod.swap := by
  ext e
  rw [mem_removeStarEdges_iff]
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hS, hP⟩
    exact ⟨(e.2, e.1), ⟨hS, hP⟩, Prod.ext rfl rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨habS, habP⟩, hswap⟩
    have h1 : b = e.1 := (Prod.ext_iff.mp hswap).1
    have h2 : a = e.2 := (Prod.ext_iff.mp hswap).2
    exact ⟨h1 ▸ h2 ▸ habS, h1 ▸ h2 ▸ habP⟩

/-- The vertex set `V'` of the reduced cyclic polygon obtained by removing `S` from `P`. -/
noncomputable def removeStarVertices (P S : CyclicPolygon) : Finset Circle :=
  edgeVertices (removeStarEdges P S)

/-- Definitional equation for `CyclicPolygon.removeStarVertices`. -/
lemma removeStarVertices_def (P S : CyclicPolygon) :
    removeStarVertices P S = edgeVertices (removeStarEdges P S) := by
  rw [removeStarVertices]

/-- Membership characterization for `CyclicPolygon.removeStarVertices`. -/
@[simp, grind =]
lemma mem_removeStarVertices_iff {P S : CyclicPolygon} {w : Circle} :
    w ∈ removeStarVertices P S ↔ ∃ y : Circle, (w, y) ∈ removeStarEdges P S := by
  rw [removeStarVertices_def, mem_edgeVertices_iff]

/-- The set of diagonals of `P` that appear as edges of `S` not on the boundary of `P`. -/
noncomputable def starBoundaryDiags (P S : CyclicPolygon) : Finset (Sym2 Circle) := by
  classical
  exact (S.edges \ P.edges).image fun e ↦ s(e.1, e.2)

/-- Membership characterization for `CyclicPolygon.starBoundaryDiags`. -/
@[simp, grind =]
lemma mem_starBoundaryDiags_iff {P S : CyclicPolygon} {d : Sym2 Circle} :
    d ∈ starBoundaryDiags P S ↔ ∃ u v : Circle, (u, v) ∈ S.edges ∧ (u, v) ∉ P.edges ∧
      d = s(u, v) := by
  classical
  change d ∈ (S.edges \ P.edges).image (fun e ↦ s(e.1, e.2)) ↔ _
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hS, hP⟩, rfl⟩
    exact ⟨u, v, hS, hP, rfl⟩
  · rintro ⟨u, v, hS, hP, rfl⟩
    exact ⟨(u, v), ⟨hS, hP⟩, rfl⟩

/-- Definitional equation for `CyclicPolygon.starBoundaryDiags`. -/
lemma starBoundaryDiags_def (P S : CyclicPolygon)
    [DecidableEq (Circle × Circle)] [DecidableEq (Sym2 Circle)] :
    starBoundaryDiags P S = (S.edges \ P.edges).image fun e ↦ s(e.1, e.2) := by
  ext d
  rw [mem_starBoundaryDiags_iff]
  simp only [Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨u, v, hS, hP, rfl⟩
    exact ⟨(u, v), ⟨hS, hP⟩, rfl⟩
  · rintro ⟨⟨u, v⟩, ⟨hS, hP⟩, rfl⟩
    exact ⟨u, v, hS, hP, rfl⟩

/-- The reduced cyclic polygon `P(V', E')` obtained by removing `S` from `P`. -/
noncomputable def removeStarPoly (P S : CyclicPolygon)
    (hC : IsCycleEdges (removeStarEdges P S)) : CyclicPolygon :=
  cycleOfEdges (removeStarEdges P S) hC

/-- Definitional equation for `CyclicPolygon.removeStarPoly`. -/
lemma removeStarPoly_def (P S : CyclicPolygon) (hC : IsCycleEdges (removeStarEdges P S)) :
    removeStarPoly P S hC = cycleOfEdges (removeStarEdges P S) hC := by
  rw [removeStarPoly]

/-- The vertex set of `removeStarPoly P S hC` is `removeStarVertices P S`. -/
@[simp]
lemma removeStarPoly_vertices (P S : CyclicPolygon) (hC : IsCycleEdges (removeStarEdges P S)) :
    (removeStarPoly P S hC).vertices = removeStarVertices P S := by
  rw [removeStarPoly_def, cycleOfEdges_vertices, removeStarVertices_def]

/-- The edge set of `removeStarPoly P S hC` is `removeStarEdges P S`. -/
@[simp]
lemma removeStarPoly_edges (P S : CyclicPolygon) (hC : IsCycleEdges (removeStarEdges P S)) :
    (removeStarPoly P S hC).edges = removeStarEdges P S := by
  rw [removeStarPoly_def, cycleOfEdges_edges]

end BorderStarRemovalDefs

section BorderStarRemovalGeometry

/-- If removing `S` from `P` leaves no edges, then `S = P`. -/
theorem eq_of_removeStarEdges_eq_empty {P S : CyclicPolygon}
    (h : removeStarEdges P S = ∅) : S = P := by
  have hedges : S.edges = P.edges := by
    ext e
    constructor
    · intro heS
      by_contra heP
      have hmem : (e.2, e.1) ∈ removeStarEdges P S :=
        mem_removeStarEdges_iff.mpr (Or.inr ⟨heS, heP⟩)
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
    · intro heP
      by_contra heS
      have hmem : e ∈ removeStarEdges P S :=
        mem_removeStarEdges_iff.mpr (Or.inl ⟨heP, heS⟩)
      rw [h] at hmem
      exact Finset.notMem_empty _ hmem
  have hverts : S.vertices = P.vertices := by
    rw [← edgeVertices_edges_eq S, hedges, edgeVertices_edges_eq P]
  exact CyclicPolygon.ext hverts hedges

private lemma star_vertices_subset {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) : S.vertices ⊆ P.vertices := by
  obtain ⟨_, ⟨D, hD, hSD⟩, _⟩ := isStarAtVertex_iff.mp h
  intro w hw
  have he : (w, S.next w) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hSD, S.next_edge_mem hw⟩
  exact (mem_vertices_of_mem_allEdges hD.1 he).1

private lemma isLinkable_of_star_edge_not_mem {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) {a b : Circle} (habS : (a, b) ∈ S.edges)
    (habP : (a, b) ∉ P.edges) : P.IsLinkable a b := by
  obtain ⟨_, ⟨D, hD, hSD⟩, _⟩ := isStarAtVertex_iff.mp h
  have hall : (a, b) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hSD, habS⟩
  have hdir : (a, b) ∈ directedDiags D := (mem_allEdges_iff.mp hall).resolve_left habP
  exact isDiag_mk_iff.mp
    (mem_linkablePairs_iff.mp (hD.1 ((mem_directedDiags_of_subset hD.1).mp hdir)))

private lemma next_iterate_mod_star {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {a : Circle} (ha : a ∈ S.vertices) (m : ℕ) :
    S.next^[m % (2 * k + 1)] a = S.next^[m] a := by
  have hper := (IsStar.next_iterate_card ⟨k, hS⟩ ha).1
  rw [hS.2.1] at hper
  have hmul : ∀ q : ℕ, S.next^[q * (2 * k + 1)] a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
  conv_rhs =>
    rw [← Nat.mod_add_div m (2 * k + 1), Function.iterate_add_apply, Nat.mul_comm (2 * k + 1), hmul]

private lemma borderCandidate_vertex_has_poly_edge {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (hbc : P.IsBorderCandidate v S) {w : Circle} (hw : w ∈ S.vertices) :
    (S.prev w, w) ∈ P.edges ∨ (w, S.next w) ∈ P.edges := by
  have hSv := hbc.isStarAtVertex
  obtain ⟨hvP, _, hprev_S⟩ := isStarAtVertex_iff.mp hSv
  obtain ⟨k, hSk⟩ := hSv.isStar
  have hr : S.rotationNumber = k := hSk.rotationNumber_eq
  obtain ⟨m, hm⟩ := hSk.transitive_next hSv.prev_mem hw
  set r := m % (2 * k + 1)
  have hr_lt : r < 2 * k + 1 := Nat.mod_lt m (by omega)
  have hw_eq : starVertex P v S r = w := by
    rw [starVertex_def, next_iterate_mod_star hSk hSv.prev_mem m, hm]
  by_cases hr0 : r = 0
  · right
    have hw0 : w = P.prev v := by rw [← hw_eq, hr0, starVertex_zero]
    have hnext0 : S.next w = v := by
      rw [hw0]; exact (eq_next_of_edge_mem hprev_S).symm
    rw [hnext0, hw0]
    exact P.prev_edge_mem hvP
  · by_cases hodd : r % 2 = 1
    · right
      set i := (r + 1) / 2
      have h1 : 2 * i - 1 = r := by omega
      have h2 : 2 * i = r + 1 := by omega
      have he := (isBorderCandidate_iff.mp hbc).2 i (by omega) (by rw [hr]; omega)
      rw [h1, h2, starVertex_succ, hw_eq] at he
      exact he
    · left
      set i := r / 2
      have h1 : 2 * i - 1 = r - 1 := by omega
      have h2 : 2 * i = r := by omega
      have he := (isBorderCandidate_iff.mp hbc).2 i (by omega) (by rw [hr]; omega)
      rw [h1, h2, hw_eq] at he
      have hprev_eq : starVertex P v S (r - 1) = S.prev w := by
        have hr_succ : r - 1 + 1 = r := by omega
        have hstep := prev_starVertex_succ hSv.prev_mem (r - 1)
        rw [hr_succ, hw_eq] at hstep
        exact hstep.symm
      rwa [hprev_eq] at he

private lemma prev_edge_mem_iff_star {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∈ S.vertices) :
    (P.prev w, w) ∈ S.edges ↔ (S.prev w, w) ∈ P.edges := by
  constructor
  · intro h
    have heq : P.prev w = S.prev w := eq_prev_of_edge_mem h
    rw [← heq]; exact P.prev_edge_mem hwP
  · intro h
    have heq : S.prev w = P.prev w := eq_prev_of_edge_mem h
    rw [← heq]; exact S.prev_edge_mem hwS

private lemma next_edge_mem_iff_star {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∈ S.vertices) :
    (w, P.next w) ∈ S.edges ↔ (w, S.next w) ∈ P.edges := by
  constructor
  · intro h
    have heq : P.next w = S.next w := eq_next_of_edge_mem h
    rw [← heq]; exact P.next_edge_mem hwP
  · intro h
    have heq : S.next w = P.next w := eq_next_of_edge_mem h
    rw [← heq]; exact S.next_edge_mem hwS

private lemma in_out_of_not_mem_star {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∉ S.vertices) :
    (∀ u, (u, w) ∈ removeStarEdges P S ↔ u = P.prev w) ∧
    (∀ z, (w, z) ∈ removeStarEdges P S ↔ z = P.next w) := by
  constructor
  · intro u
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hS, _⟩)
      · exact eq_prev_of_edge_mem hP
      · exact (hwS (S.edges_subset _ hS).1).elim
    · rintro rfl
      exact Or.inl ⟨P.prev_edge_mem hwP, fun hS ↦ hwS (S.edges_subset _ hS).2⟩
  · intro z
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hS, _⟩)
      · exact eq_next_of_edge_mem hP
      · exact (hwS (S.edges_subset _ hS).2).elim
    · rintro rfl
      exact Or.inl ⟨P.next_edge_mem hwP, fun hS ↦ hwS (S.edges_subset _ hS).1⟩

private lemma no_incident_of_both_poly_edges {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∈ S.vertices)
    (hprev : (S.prev w, w) ∈ P.edges) (hnext : (w, S.next w) ∈ P.edges) :
    (∀ u, (u, w) ∉ removeStarEdges P S) ∧ (∀ z, (w, z) ∉ removeStarEdges P S) := by
  constructor
  · intro u hu
    rcases mem_removeStarEdges_iff.mp hu with ⟨hP, hnotS⟩ | ⟨hS, hnotP⟩
    · rw [eq_prev_of_edge_mem hP] at hnotS
      exact hnotS ((prev_edge_mem_iff_star hwP hwS).mpr hprev)
    · rw [eq_next_of_edge_mem hS] at hnotP
      exact hnotP hnext
  · intro z hz
    rcases mem_removeStarEdges_iff.mp hz with ⟨hP, hnotS⟩ | ⟨hS, hnotP⟩
    · rw [eq_next_of_edge_mem hP] at hnotS
      exact hnotS ((next_edge_mem_iff_star hwP hwS).mpr hnext)
    · rw [eq_prev_of_edge_mem hS] at hnotP
      exact hnotP hprev

private lemma in_out_of_prev_poly_next_diag {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∈ S.vertices)
    (hprev : (S.prev w, w) ∈ P.edges) (hnext : (w, S.next w) ∉ P.edges) :
    (∀ u, (u, w) ∈ removeStarEdges P S ↔ u = S.next w) ∧
    (∀ z, (w, z) ∈ removeStarEdges P S ↔ z = P.next w) := by
  constructor
  · intro u
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, hnotS⟩ | ⟨hS, _⟩)
      · rw [eq_prev_of_edge_mem hP] at hnotS
        exact (hnotS ((prev_edge_mem_iff_star hwP hwS).mpr hprev)).elim
      · exact eq_next_of_edge_mem hS
    · rintro rfl
      exact Or.inr ⟨S.next_edge_mem hwS, hnext⟩
  · intro z
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hS, hnotP⟩)
      · exact eq_next_of_edge_mem hP
      · rw [eq_prev_of_edge_mem hS] at hnotP
        exact (hnotP hprev).elim
    · rintro rfl
      refine Or.inl ⟨P.next_edge_mem hwP, fun hS ↦ hnext ?_⟩
      exact (next_edge_mem_iff_star hwP hwS).mp hS

private lemma in_out_of_prev_diag_next_poly {P S : CyclicPolygon} {w : Circle}
    (hwP : w ∈ P.vertices) (hwS : w ∈ S.vertices)
    (hprev : (S.prev w, w) ∉ P.edges) (hnext : (w, S.next w) ∈ P.edges) :
    (∀ u, (u, w) ∈ removeStarEdges P S ↔ u = P.prev w) ∧
    (∀ z, (w, z) ∈ removeStarEdges P S ↔ z = S.prev w) := by
  constructor
  · intro u
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, _⟩ | ⟨hS, hnotP⟩)
      · exact eq_prev_of_edge_mem hP
      · rw [eq_next_of_edge_mem hS] at hnotP
        exact (hnotP hnext).elim
    · rintro rfl
      refine Or.inl ⟨P.prev_edge_mem hwP, fun hS ↦ hprev ?_⟩
      exact (prev_edge_mem_iff_star hwP hwS).mp hS
  · intro z
    rw [mem_removeStarEdges_iff]
    constructor
    · rintro (⟨hP, hnotS⟩ | ⟨hS, _⟩)
      · rw [eq_next_of_edge_mem hP] at hnotS
        exact (hnotS ((next_edge_mem_iff_star hwP hwS).mpr hnext)).elim
      · exact eq_prev_of_edge_mem hS
    · rintro rfl
      exact Or.inr ⟨S.prev_edge_mem hwS, hprev⟩

private lemma mem_P_vertices_of_mem_removeStarEdges {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (h : P.IsStarAtVertex v S) {a b : Circle}
    (hab : (a, b) ∈ removeStarEdges P S) : a ∈ P.vertices ∧ b ∈ P.vertices := by
  rcases mem_removeStarEdges_iff.mp hab with ⟨hP, _⟩ | ⟨hS, _⟩
  · exact P.edges_subset _ hP
  · have hsub := star_vertices_subset h
    exact ⟨hsub (S.edges_subset _ hS).2, hsub (S.edges_subset _ hS).1⟩

/-- Every vertex of `removeStarVertices P S` is a vertex of `P`. -/
lemma removeStarVertices_subset {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (h : P.IsStarAtVertex v S) : removeStarVertices P S ⊆ P.vertices := by
  intro w hw
  obtain ⟨y, hy⟩ := mem_removeStarVertices_iff.mp hw
  exact (mem_P_vertices_of_mem_removeStarEdges h hy).1

/-- For any border-star candidate `S` at `v`, the vertex `v` is removed from
`removeStarVertices`. -/
lemma not_mem_removeStarVertices_self {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) : v ∉ removeStarVertices P S := by
  have hSv := hbc.isStarAtVertex
  obtain ⟨hvP, _, hprev_S⟩ := isStarAtVertex_iff.mp hSv
  have hvS : v ∈ S.vertices := hSv.mem
  have hprev_eq : S.prev v = P.prev v := (eq_prev_of_edge_mem hprev_S).symm
  have hprev_P : (S.prev v, v) ∈ P.edges := hprev_eq ▸ P.prev_edge_mem hvP
  have hnext_P : (v, S.next v) ∈ P.edges := by
    have he := (isBorderCandidate_iff.mp hbc).2 1 le_rfl S.rotationNumber_pos
    have h1 : starVertex P v S 1 = v := starVertex_one hprev_S
    have h2 : starVertex P v S 2 = S.next v := by rw [starVertex_succ, h1]
    simpa only [h1, h2] using he
  intro hv_rem
  obtain ⟨z, hz⟩ := mem_removeStarVertices_iff.mp hv_rem
  exact (no_incident_of_both_poly_edges hvP hvS hprev_P hnext_P).2 z hz

/-- Removing a border-star candidate strictly decreases the number of vertices. -/
theorem card_removeStarVertices_lt {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) : (removeStarVertices P S).card < P.vertices.card := by
  have hvP : v ∈ P.vertices := (isStarAtVertex_iff.mp hbc.isStarAtVertex).1
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨removeStarVertices_subset hbc.isStarAtVertex, fun heq ↦ ?_⟩)
  exact not_mem_removeStarVertices_self hbc (heq ▸ hvP)

/-- When nonempty, `removeStarEdges P S` forms a valid cyclic polygon edge set for any border-star
candidate `S` at `v`. -/
theorem isCycleEdges_removeStarEdges {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hne : (removeStarEdges P S).Nonempty) :
    IsCycleEdges (removeStarEdges P S) := by
  have hSv := hbc.isStarAtVertex
  have hlocal : ∀ w ∈ P.vertices,
      ((∀ u, (u, w) ∉ removeStarEdges P S) ∧ (∀ z, (w, z) ∉ removeStarEdges P S)) ∨
      (∃ u z : Circle,
        (∀ a, (a, w) ∈ removeStarEdges P S ↔ a = u) ∧
        (∀ b, (w, b) ∈ removeStarEdges P S ↔ b = z) ∧
        Circle.IsStrictCyclicTriple u w z) := by
    intro w hwP
    by_cases hwS : w ∈ S.vertices
    · rcases borderCandidate_vertex_has_poly_edge hbc hwS with hprev | hnext
      · by_cases hnext : (w, S.next w) ∈ P.edges
        · exact Or.inl (no_incident_of_both_poly_edges hwP hwS hprev hnext)
        · right
          obtain ⟨hin, hout⟩ := in_out_of_prev_poly_next_diag hwP hwS hprev hnext
          have hlink := isLinkable_of_star_edge_not_mem hSv (S.next_edge_mem hwS) hnext
          have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
            (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate
          have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp hlink.2.2.1
          have htr : Circle.IsStrictCyclicTriple (S.next w) w (P.next w) :=
            (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨htrP.1, hio.1⟩).rotate.rotate
          exact ⟨S.next w, P.next w, hin, hout, htr⟩
      · by_cases hprev : (S.prev w, w) ∈ P.edges
        · exact Or.inl (no_incident_of_both_poly_edges hwP hwS hprev hnext)
        · right
          obtain ⟨hin, hout⟩ := in_out_of_prev_diag_next_poly hwP hwS hprev hnext
          have hlink := (isLinkable_of_star_edge_not_mem hSv (S.prev_edge_mem hwS) hprev).symm
          have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
            (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate
          have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp hlink.2.2.1
          have htr : Circle.IsStrictCyclicTriple (P.prev w) w (S.prev w) :=
            (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
              ⟨htrP.1.trans hio.1, hio.2⟩).rotate.rotate
          exact ⟨P.prev w, S.prev w, hin, hout, htr⟩
    · right
      obtain ⟨hin, hout⟩ := in_out_of_not_mem_star hwP hwS
      exact ⟨P.prev w, P.next w, hin, hout, P.prev_vertex_next_isStrictCyclicTriple hwP⟩
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · intro ⟨u, w⟩ huw
    have hwP : w ∈ P.vertices := (mem_P_vertices_of_mem_removeStarEdges hSv huw).2
    rcases hlocal w hwP with ⟨hno_in, _⟩ | ⟨_, z, _, hout, _⟩
    · exact (hno_in u huw).elim
    · exact mem_edgeVertices_iff.mpr ⟨z, (hout z).mpr rfl⟩
  · intro w hw
    obtain ⟨y, hy⟩ := mem_edgeVertices_iff.mp hw
    have hwP : w ∈ P.vertices := (mem_P_vertices_of_mem_removeStarEdges hSv hy).1
    rcases hlocal w hwP with ⟨_, hno_out⟩ | ⟨u, _, hin, _, _⟩
    · exact (hno_out y hy).elim
    · exact ⟨u, (hin u).mpr rfl, fun a ha ↦ (hin a).mp ha⟩
  · intro w hw
    obtain ⟨y, hy⟩ := mem_edgeVertices_iff.mp hw
    have hwP : w ∈ P.vertices := (mem_P_vertices_of_mem_removeStarEdges hSv hy).1
    rcases hlocal w hwP with ⟨_, hno_out⟩ | ⟨_, z, _, hout, _⟩
    · exact (hno_out y hy).elim
    · exact ⟨z, (hout z).mpr rfl, fun b hb ↦ (hout b).mp hb⟩
  · intro u w z huw hwz
    have hwP : w ∈ P.vertices := (mem_P_vertices_of_mem_removeStarEdges hSv huw).2
    rcases hlocal w hwP with ⟨hno_in, _⟩ | ⟨u₀, z₀, hin, hout, htr⟩
    · exact (hno_in u huw).elim
    · rw [(hin u).mp huw, (hout z).mp hwz]
      exact htr

/-- The vertices of `removeStarVertices P S` are precisely those vertices of `P` incident to at
least one edge of `removeStarEdges P S`. -/
lemma mem_removeStarVertices_iff_incident {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) {w : Circle} :
    w ∈ removeStarVertices P S ↔
      w ∈ P.vertices ∧ ∃ y : Circle, (w, y) ∈ removeStarEdges P S ∨ (y, w) ∈ removeStarEdges P S :=
  by
  constructor
  · intro hw
    obtain ⟨y, hy⟩ := mem_removeStarVertices_iff.mp hw
    exact ⟨removeStarVertices_subset hbc.isStarAtVertex hw, y, Or.inl hy⟩
  · rintro ⟨hwP, y, hy | hy⟩
    · exact mem_removeStarVertices_iff.mpr ⟨y, hy⟩
    · have hne : (removeStarEdges P S).Nonempty := ⟨(y, w), hy⟩
      exact (isCycleEdges_removeStarEdges hbc hne).2.1 (y, w) hy

private lemma removeStarPoly_local_angles {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {w : Circle} (hw : w ∈ (removeStarPoly P S hC).vertices) :
    (w ∉ S.vertices ∧ (removeStarPoly P S hC).prev w = P.prev w ∧
      (removeStarPoly P S hC).next w = P.next w) ∨
    (w ∈ S.vertices ∧ S.prev w = P.prev w ∧
      (removeStarPoly P S hC).prev w = S.next w ∧
      (removeStarPoly P S hC).next w = P.next w ∧
      Circle.angleDiff w (P.next w) < Circle.angleDiff w (S.next w) ∧
      Circle.angleDiff w (S.next w) < Circle.angleDiff w (P.prev w)) ∨
    (w ∈ S.vertices ∧ S.next w = P.next w ∧
      (removeStarPoly P S hC).prev w = P.prev w ∧
      (removeStarPoly P S hC).next w = S.prev w ∧
      Circle.angleDiff w (P.next w) < Circle.angleDiff w (S.prev w) ∧
      Circle.angleDiff w (S.prev w) < Circle.angleDiff w (P.prev w)) := by
  set P' := removeStarPoly P S hC
  have hSv := hbc.isStarAtVertex
  have hwP : w ∈ P.vertices := removeStarVertices_subset hSv hw
  have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate
  by_cases hwS : w ∈ S.vertices
  · rcases borderCandidate_vertex_has_poly_edge hbc hwS with hprev | hnext
    · by_cases hnext : (w, S.next w) ∈ P.edges
      · exfalso
        exact (no_incident_of_both_poly_edges hwP hwS hprev hnext).2 (P'.next w)
          (P'.next_edge_mem hw)
      · right; left
        obtain ⟨hin, hout⟩ := in_out_of_prev_poly_next_diag hwP hwS hprev hnext
        have hlink := isLinkable_of_star_edge_not_mem hSv (S.next_edge_mem hwS) hnext
        have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp hlink.2.2.1
        refine ⟨hwS, eq_prev_of_edge_mem hprev, (hin (P'.prev w)).mp (P'.prev_edge_mem hw),
          (hout (P'.next w)).mp (P'.next_edge_mem hw), hio.1, hio.2⟩
    · by_cases hprev : (S.prev w, w) ∈ P.edges
      · exfalso
        exact (no_incident_of_both_poly_edges hwP hwS hprev hnext).2 (P'.next w)
          (P'.next_edge_mem hw)
      · right; right
        obtain ⟨hin, hout⟩ := in_out_of_prev_diag_next_poly hwP hwS hprev hnext
        have hlink := (isLinkable_of_star_edge_not_mem hSv (S.prev_edge_mem hwS) hprev).symm
        have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp hlink.2.2.1
        refine ⟨hwS, eq_next_of_edge_mem hnext, (hin (P'.prev w)).mp (P'.prev_edge_mem hw),
          (hout (P'.next w)).mp (P'.next_edge_mem hw), hio.1, hio.2⟩
  · left
    obtain ⟨hin, hout⟩ := in_out_of_not_mem_star hwP hwS
    exact ⟨hwS, (hin (P'.prev w)).mp (P'.prev_edge_mem hw),
      (hout (P'.next w)).mp (P'.next_edge_mem hw)⟩

private lemma split_angle_of_removeStarPoly {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {w z : Circle} (hw : w ∈ (removeStarPoly P S hC).vertices)
    (hz : Circle.IsStrictCyclicTriple ((removeStarPoly P S hC).next w) z
      ((removeStarPoly P S hC).prev w)) :
    Circle.IsStrictCyclicTriple (P.next w) z (P.prev w) := by
  have hwP : w ∈ P.vertices := removeStarVertices_subset hbc.isStarAtVertex hw
  have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate
  rcases removeStarPoly_local_angles hbc hC hw with
      ⟨_, hp, hn⟩ | ⟨_, _, hp, hn, h1, h2⟩ | ⟨_, _, hp, hn, h1, h2⟩
  · rwa [hp, hn] at hz
  · rw [hp, hn] at hz
    have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h1).mp hz
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mpr ⟨hio.1, hio.2.trans h2⟩
  · rw [hp, hn] at hz
    have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h2).mp hz
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mpr ⟨h1.trans hio.1, hio.2⟩

private lemma split_angle_removeStarPoly_of_not_star {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {w z : Circle} (hw : w ∈ (removeStarPoly P S hC).vertices)
    (hzP : Circle.IsStrictCyclicTriple (P.next w) z (P.prev w))
    (hnotS : w ∈ S.vertices → z ≠ S.next w ∧ z ≠ S.prev w ∧
      ¬ Circle.IsStrictCyclicTriple (S.next w) z (S.prev w)) :
    Circle.IsStrictCyclicTriple ((removeStarPoly P S hC).next w) z
      ((removeStarPoly P S hC).prev w) := by
  have hwP : w ∈ P.vertices := removeStarVertices_subset hbc.isStarAtVertex hw
  have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hwP).rotate
  have hz_io := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp hzP
  rcases removeStarPoly_local_angles hbc hC hw with
      ⟨_, hp, hn⟩ | ⟨hwS, hSp, hp, hn, h1, h2⟩ | ⟨hwS, hSn, hp, hn, h1, h2⟩
  · rwa [hp, hn]
  · obtain ⟨hne_n, _, hnot_tr⟩ := hnotS hwS
    rw [hp, hn]
    have hlt : Circle.angleDiff w z < Circle.angleDiff w (S.next w) := by
      rcases lt_trichotomy (Circle.angleDiff w z) (Circle.angleDiff w (S.next w)) with h | h | h
      · exact h
      · exact (Circle.angleDiff_ne_of_ne hne_n h).elim
      · exfalso
        apply hnot_tr
        rw [hSp]
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h2).mpr ⟨h, hz_io.2⟩
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h1).mpr ⟨hz_io.1, hlt⟩
  · obtain ⟨_, hne_p, hnot_tr⟩ := hnotS hwS
    rw [hp, hn]
    have hgt : Circle.angleDiff w (S.prev w) < Circle.angleDiff w z := by
      rcases lt_trichotomy (Circle.angleDiff w (S.prev w)) (Circle.angleDiff w z) with h | h | h
      · exact h
      · exact (Circle.angleDiff_ne_of_ne hne_p.symm h).elim
      · exfalso
        apply hnot_tr
        rw [hSn]
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h1).mpr ⟨hz_io.1, h⟩
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h2).mpr ⟨hgt, hz_io.2⟩

private lemma star_angle_mem_Ioc_of_allEdges {Q : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : Q.IsStarDecomp D) {T : CyclicPolygon} (hT : T ∈ Q.starDecompStars D)
    {w t : Circle} (hwT : w ∈ T.vertices)
    (ht : t = T.prev w ∨ Circle.IsStrictCyclicTriple (T.next w) t (T.prev w)) :
    Circle.angleDiff w (Q.next w) < Circle.angleDiff w t ∧
      Circle.angleDiff w t ≤ Circle.angleDiff w (Q.prev w) := by
  have hin : (T.prev w, w) ∈ Q.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨T, hT, T.prev_edge_mem hwT⟩
  have hout : (w, T.next w) ∈ Q.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨T, hT, T.next_edge_mem hwT⟩
  have hwQ : w ∈ Q.vertices := (mem_vertices_of_mem_allEdges hD.1 hout).1
  have htrQ := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (Q.prev_vertex_next_isStrictCyclicTriple hwQ).rotate
  have htrT := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (T.prev_vertex_next_isStrictCyclicTriple hwT).rotate
  have hin_ang : Circle.angleDiff w (Q.next w) < Circle.angleDiff w (T.prev w) ∧
      Circle.angleDiff w (T.prev w) ≤ Circle.angleDiff w (Q.prev w) := by
    rcases mem_allEdges_iff.mp hin with hQ | hdiag
    · rw [eq_prev_of_edge_mem hQ]; exact ⟨htrQ.2, le_rfl⟩
    · have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
        (hD.1 ((mem_directedDiags_of_subset hD.1).mp hdiag)))
      have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrQ.2).mp hlink.2.2.2
      exact ⟨hio.1, hio.2.le⟩
  have hout_ang : Circle.angleDiff w (Q.next w) ≤ Circle.angleDiff w (T.next w) ∧
      Circle.angleDiff w (T.next w) < Circle.angleDiff w (Q.prev w) := by
    rcases mem_allEdges_iff.mp hout with hQ | hdiag
    · rw [eq_next_of_edge_mem hQ]; exact ⟨le_rfl, htrQ.2⟩
    · have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
        (hD.1 ((mem_directedDiags_of_subset hD.1).mp hdiag)))
      have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrQ.2).mp hlink.2.2.1
      exact ⟨hio.1.le, hio.2⟩
  rcases ht with rfl | htr_t
  · exact hin_ang
  · have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrT.2).mp htr_t
    exact ⟨hout_ang.1.trans_lt hio.1, hio.2.le.trans hin_ang.2⟩

private lemma not_areOverlapped_star_removeStarPoly {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D_sub : Finset (Sym2 Circle)} (hD_sub : (removeStarPoly P S hC).IsStarDecomp D_sub)
    {T : CyclicPolygon} (hT : T ∈ (removeStarPoly P S hC).starDecompStars D_sub)
    {w : Circle} (hwS : w ∈ S.vertices) (hwT : w ∈ T.vertices) :
    ¬ AreOverlapped (S.prev w) w (S.next w) (T.prev w) w (T.next w) := by
  set P' := removeStarPoly P S hC
  have hwP' : w ∈ P'.vertices := by
    have he : (w, T.next w) ∈ P'.allEdges D_sub :=
      hD_sub.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨T, hT, T.next_edge_mem hwT⟩
    exact (mem_vertices_of_mem_allEdges hD_sub.1 he).1
  rintro ⟨_, t, htS, htT⟩
  have ht_P' := star_angle_mem_Ioc_of_allEdges hD_sub hT hwT htT
  rcases removeStarPoly_local_angles hbc hC hwP' with
      ⟨hnot, _, _⟩ | ⟨_, hSp, hp, hn, _, h2⟩ | ⟨_, hSn, hp, hn, h1, _⟩
  · exact hnot hwS
  · rw [hp, hn] at ht_P'
    rcases htS with rfl | htr_t
    · rw [hSp] at ht_P'; linarith
    · rw [hSp] at htr_t
      have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h2).mp htr_t
      linarith
  · rw [hp, hn] at ht_P'
    rcases htS with rfl | htr_t
    · linarith
    · rw [hSn] at htr_t
      have hio := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h1).mp htr_t
      linarith

end BorderStarRemovalGeometry

section BorderStarRemovalDecomp

private lemma mem_directedDiags_starBoundaryDiags_iff {P S : CyclicPolygon} {e : Circle × Circle} :
    e ∈ directedDiags (starBoundaryDiags P S) ↔
      (e ∈ S.edges ∧ e ∉ P.edges) ∨ ((e.2, e.1) ∈ S.edges ∧ (e.2, e.1) ∉ P.edges) := by
  rcases e with ⟨a, b⟩
  rw [mem_directedDiags_iff, mem_starBoundaryDiags_iff]
  constructor
  · rintro ⟨⟨u, v, hS, hP, hsym⟩, _⟩
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hS, hP⟩
    · exact Or.inr ⟨hS, hP⟩
  · rintro (⟨hS, hP⟩ | ⟨hS, hP⟩)
    · exact ⟨⟨a, b, hS, hP, rfl⟩, S.ne_of_edge_mem hS⟩
    · exact ⟨⟨b, a, hS, hP, Sym2.eq_swap⟩, (S.ne_of_edge_mem hS).symm⟩

private lemma mem_directedDiags_union_iff (A B : Finset (Sym2 Circle)) [DecidableEq (Sym2 Circle)]
    (e : Circle × Circle) :
    e ∈ directedDiags (A ∪ B) ↔ e ∈ directedDiags A ∨ e ∈ directedDiags B := by
  simp only [mem_directedDiags_iff, Finset.mem_union]
  tauto

private lemma mem_removeStarEdges_or_mem_star_edges_iff (P S : CyclicPolygon) (e : Circle × Circle)
    :
    e ∈ removeStarEdges P S ∨ e ∈ S.edges ↔ e ∈ P.allEdges (starBoundaryDiags P S) := by
  simp only [mem_removeStarEdges_iff, mem_allEdges_iff, mem_directedDiags_starBoundaryDiags_iff]
  tauto

private lemma disjoint_removeStarEdges_star_edges (P S : CyclicPolygon) :
    Disjoint (removeStarEdges P S) S.edges := by
  rw [Finset.disjoint_left]
  intro ⟨a, b⟩ hrem hS
  rcases mem_removeStarEdges_iff.mp hrem with ⟨_, hnotS⟩ | ⟨hrev, _⟩
  · exact hnotS hS
  · exact S.rev_not_edge_mem hS hrev

/-- Every boundary diagonal of a star `S ∈ P.starDecompStars D` belongs to `D`. -/
lemma starBoundaryDiags_subset {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D) :
    starBoundaryDiags P S ⊆ D := by
  intro d hd
  obtain ⟨u, v, huvS, huvP, rfl⟩ := mem_starBoundaryDiags_iff.mp hd
  have hall : (u, v) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S, hS, huvS⟩
  have hdir : (u, v) ∈ directedDiags D := (mem_allEdges_iff.mp hall).resolve_left huvP
  exact (mem_directedDiags_of_subset hD.1).mp hdir

private lemma not_both_poly_edges_of_shared_star {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S T : CyclicPolygon} (hS : S ∈ P.starDecompStars D)
    (hT : T ∈ P.starDecompStars D) (hTS : T ≠ S) {x : Circle} (hxP : x ∈ P.vertices)
    (hxS : x ∈ S.vertices) (hxT : x ∈ T.vertices)
    (hprev : (S.prev x, x) ∈ P.edges) (hnext : (x, S.next x) ∈ P.edges) : False := by
  have hSp : S.prev x = P.prev x := eq_prev_of_edge_mem hprev
  have hSn : S.next x = P.next x := eq_next_of_edge_mem hnext
  have htrP := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hxP).rotate
  have hTp_ang := star_angle_mem_Ioc_of_allEdges hD hT hxT (Or.inl rfl)
  have hov : AreOverlapped (T.prev x) x (T.next x) (S.prev x) x (S.next x) := by
    refine ⟨rfl, T.prev x, Or.inl rfl, ?_⟩
    rw [hSp, hSn]
    rcases eq_or_ne (T.prev x) (P.prev x) with heq | hne
    · exact Or.inl heq
    · right
      have hlt : Circle.angleDiff x (T.prev x) < Circle.angleDiff x (P.prev x) :=
        lt_of_le_of_ne hTp_ang.2 (Circle.angleDiff_ne_of_ne hne)
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mpr ⟨hTp_ang.1, hlt⟩
  exact hD.areIndependent T hT S hS hTS x hxT hxS hov

private lemma sdiff_starBoundaryDiags_subset_linkablePairs {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)] (hD : P.IsStarDecomp D)
    (hS : S ∈ P.starDecompStars D) :
    D \ starBoundaryDiags P S ⊆ (removeStarPoly P S hC).linkablePairs := by
  set P' := removeStarPoly P S hC
  intro d hd
  obtain ⟨hdD, hd_notB⟩ := Finset.mem_sdiff.mp hd
  refine Sym2.ind (fun a b habD hab_notB ↦ ?_) d hdD hd_notB
  have hlinkP : P.IsLinkable a b := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 habD))
  have hhalf : ∀ x y : Circle, s(x, y) ∈ D → s(x, y) ∉ starBoundaryDiags P S → P.IsLinkable x y →
      x ∈ P'.vertices ∧ Circle.IsStrictCyclicTriple (P'.next x) y (P'.prev x) := by
    intro x y hxyD hxy_notB hlink_xy
    have hxy_dir : (x, y) ∈ directedDiags D := (mem_directedDiags_of_subset hD.1).mpr hxyD
    have hyx_dir : (y, x) ∈ directedDiags D := mem_directedDiags_symm hxy_dir
    have hxy_notS : (x, y) ∉ S.edges := fun hxyS ↦
      hxy_notB (mem_starBoundaryDiags_iff.mpr ⟨x, y, hxyS, hlink_xy.not_edge_mem, rfl⟩)
    have hyx_notS : (y, x) ∉ S.edges := fun hyxS ↦
      hxy_notB (mem_starBoundaryDiags_iff.mpr
        ⟨y, x, hyxS, hlink_xy.not_rev_edge_mem, Sym2.eq_swap⟩)
    have hxy_all : (x, y) ∈ P.allEdges D := mem_allEdges_iff.mpr (Or.inr hxy_dir)
    have hyx_all : (y, x) ∈ P.allEdges D := mem_allEdges_iff.mpr (Or.inr hyx_dir)
    obtain ⟨T, hT_mem, hxyT⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ hxy_all)
    have hT_ne : T ≠ S := fun heq ↦ hxy_notS (heq ▸ hxyT)
    have hxT : x ∈ T.vertices := (T.edges_subset _ hxyT).1
    have hxP' : x ∈ P'.vertices := by
      rw [removeStarPoly_vertices]
      by_cases hxS : x ∈ S.vertices
      · by_contra hx_notP'
        rcases borderCandidate_vertex_has_poly_edge hbc hxS with hprev | hnext
        · have hnext : (x, S.next x) ∈ P.edges := by
            by_contra hnot
            obtain ⟨_, hout⟩ := in_out_of_prev_poly_next_diag hlink_xy.1 hxS hprev hnot
            exact hx_notP' (mem_removeStarVertices_iff.mpr ⟨P.next x, (hout (P.next x)).mpr rfl⟩)
          exact not_both_poly_edges_of_shared_star hD hS hT_mem hT_ne hlink_xy.1 hxS hxT hprev hnext
        · have hprev : (S.prev x, x) ∈ P.edges := by
            by_contra hnot
            obtain ⟨_, hout⟩ := in_out_of_prev_diag_next_poly hlink_xy.1 hxS hnot hnext
            exact hx_notP' (mem_removeStarVertices_iff.mpr ⟨S.prev x, (hout (S.prev x)).mpr rfl⟩)
          exact not_both_poly_edges_of_shared_star hD hS hT_mem hT_ne hlink_xy.1 hxS hxT hprev hnext
      · obtain ⟨_, hout⟩ := in_out_of_not_mem_star hlink_xy.1 hxS
        exact mem_removeStarVertices_iff.mpr ⟨P.next x, (hout (P.next x)).mpr rfl⟩
    refine ⟨hxP', split_angle_removeStarPoly_of_not_star hbc hC hxP' hlink_xy.2.2.1 fun hxS ↦ ?_⟩
    refine ⟨fun hyn ↦ hxy_notS (hyn ▸ S.next_edge_mem hxS),
      fun hyp ↦ hyx_notS (hyp ▸ S.prev_edge_mem hxS), fun htrS ↦ ?_⟩
    obtain ⟨T', hT'_mem, hyxT'⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ hyx_all)
    have hT'_ne : T' ≠ S := fun heq ↦ hyx_notS (heq ▸ hyxT')
    have hxT' : x ∈ T'.vertices := (T'.edges_subset _ hyxT').2
    have hpT' : y = T'.prev x := eq_prev_of_edge_mem hyxT'
    exact hD.areIndependent T' hT'_mem S hS hT'_ne x hxT' hxS
      ⟨rfl, y, Or.inl hpT', Or.inr htrS⟩
  have h1 := hhalf a b habD hab_notB hlinkP
  have h2 := hhalf b a (Sym2.eq_swap ▸ habD) (Sym2.eq_swap ▸ hab_notB) hlinkP.symm
  exact mem_linkablePairs_iff.mpr (isDiag_mk_iff.mpr ⟨h1.1, h2.1, h1.2, h2.2⟩)

private lemma allEdges_removeStarPoly_sdiff {P : CyclicPolygon} {S : CyclicPolygon}
    (hC : IsCycleEdges (removeStarEdges P S)) {D : Finset (Sym2 Circle)}
    [DecidableEq (Sym2 Circle)] [DecidableEq CyclicPolygon] (hD : P.IsStarDecomp D)
    (hS : S ∈ P.starDecompStars D) :
    (removeStarPoly P S hC).allEdges (D \ starBoundaryDiags P S) =
      familyEdges ((P.starDecompStars D).erase S) := by
  classical
  set P' := removeStarPoly P S hC
  set D_S := starBoundaryDiags P S
  have hsub : D_S ⊆ D := starBoundaryDiags_subset hD hS
  have hdisj1 : Disjoint (P'.allEdges (D \ D_S)) S.edges := by
    rw [Finset.disjoint_left]
    intro e heP' heS
    rcases mem_allEdges_iff.mp heP' with hrem | hdir
    · rw [removeStarPoly_edges] at hrem
      exact Finset.disjoint_left.mp (disjoint_removeStarEdges_star_edges P S) hrem heS
    · have hs_mem : s(e.1, e.2) ∈ D \ D_S :=
        (mem_directedDiags_of_subset (Finset.sdiff_subset.trans hD.1)).mp hdir
      obtain ⟨hsD, hs_notB⟩ := Finset.mem_sdiff.mp hs_mem
      have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD.1 hsD))
      exact hs_notB (mem_starBoundaryDiags_iff.mpr ⟨e.1, e.2, heS, hlink.not_edge_mem, rfl⟩)
  have hdisj2 : Disjoint (familyEdges ((P.starDecompStars D).erase S)) S.edges := by
    rw [Finset.disjoint_left]
    intro e heF heS
    obtain ⟨T, hT, heT⟩ := mem_familyEdges_iff.mp heF
    obtain ⟨hne, hT_mem⟩ := Finset.mem_erase.mp hT
    exact Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hT_mem hS hne) heT heS
  have hunion1 : ∀ e, e ∈ P'.allEdges (D \ D_S) ∨ e ∈ S.edges ↔ e ∈ P.allEdges D := by
    intro e
    have hrem_u := mem_removeStarEdges_or_mem_star_edges_iff P S e
    have hdir_u : e ∈ directedDiags (D \ D_S) ∨ e ∈ directedDiags D_S ↔ e ∈ directedDiags D := by
      rw [← mem_directedDiags_union_iff, Finset.sdiff_union_of_subset hsub]
    have hP'_e : e ∈ P'.allEdges (D \ D_S) ↔
        e ∈ removeStarEdges P S ∨ e ∈ directedDiags (D \ D_S) := by
      rw [mem_allEdges_iff, removeStarPoly_edges]
    rw [mem_allEdges_iff] at hrem_u
    rw [hP'_e, mem_allEdges_iff]
    tauto
  have hunion2 : ∀ e, e ∈ familyEdges ((P.starDecompStars D).erase S) ∨ e ∈ S.edges ↔
      e ∈ P.allEdges D := by
    intro e
    rw [← hD.biUnion_edges, mem_familyEdges_iff, mem_familyEdges_iff]
    constructor
    · rintro (⟨T, hT, heT⟩ | heS)
      · exact ⟨T, Finset.mem_of_mem_erase hT, heT⟩
      · exact ⟨S, hS, heS⟩
    · rintro ⟨T, hT, heT⟩
      by_cases hTS : T = S
      · exact Or.inr (hTS ▸ heT)
      · exact Or.inl ⟨T, Finset.mem_erase.mpr ⟨hTS, hT⟩, heT⟩
  ext e
  constructor
  · intro he
    have he_notS : e ∉ S.edges := Finset.disjoint_left.mp hdisj1 he
    exact ((hunion2 e).mpr ((hunion1 e).mp (Or.inl he))).resolve_right he_notS
  · intro he
    have he_notS : e ∉ S.edges := Finset.disjoint_left.mp hdisj2 he
    exact ((hunion1 e).mpr ((hunion2 e).mp (Or.inl he))).resolve_right he_notS

/-- Removing a border-star candidate `S ∈ P.starDecompStars D` yields a star decomposition
`D \ starBoundaryDiags P S` of `removeStarPoly P S hC` whose stars are
`(P.starDecompStars D).erase S`. -/
theorem IsStarDecomp.removeStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)] [DecidableEq CyclicPolygon]
    (hD : P.IsStarDecomp D) (hS : S ∈ P.starDecompStars D) :
    (removeStarPoly P S hC).IsStarDecomp (D \ starBoundaryDiags P S) ∧
      (removeStarPoly P S hC).starDecompStars (D \ starBoundaryDiags P S) =
        (P.starDecompStars D).erase S := by
  have hsub := sdiff_starBoundaryDiags_subset_linkablePairs hbc hC hD hS
  have hbi := (allEdges_removeStarPoly_sdiff hC hD hS).symm
  have hstar : ∀ T ∈ (P.starDecompStars D).erase S, T.IsStar :=
    fun T hT ↦ hD.star_of_mem (Finset.mem_of_mem_erase hT)
  have hindep : AreIndependent ((P.starDecompStars D).erase S) :=
    fun S₁ hS₁ S₂ hS₂ hne ↦
      hD.areIndependent S₁ (Finset.mem_of_mem_erase hS₁) S₂ (Finset.mem_of_mem_erase hS₂) hne
  exact ⟨isStarDecomp_iff_exists_independent_partition.mpr
      ⟨hsub, (P.starDecompStars D).erase S, hstar, hbi, hindep⟩,
    starDecompStars_eq_of_partition hsub hstar hbi hindep⟩

/-- Every linkable pair of `removeStarPoly P S hC` is a linkable pair of `P` and does not belong
to `starBoundaryDiags P S`. -/
lemma subset_linkablePairs_of_subset_removeStarPoly {P : CyclicPolygon} {v : Circle}
    {S : CyclicPolygon} (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D_sub : Finset (Sym2 Circle)} (hsub : D_sub ⊆ (removeStarPoly P S hC).linkablePairs) :
    D_sub ⊆ P.linkablePairs ∧ Disjoint D_sub (starBoundaryDiags P S) := by
  set P' := removeStarPoly P S hC
  constructor
  · intro d hd
    have hd' := hsub hd
    refine Sym2.ind (fun a b hab ↦ ?_) d hd'
    have hlink' : P'.IsLinkable a b := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp hab)
    exact mem_linkablePairs_iff.mpr (isDiag_mk_iff.mpr
      ⟨removeStarVertices_subset hbc.isStarAtVertex hlink'.1,
        removeStarVertices_subset hbc.isStarAtVertex hlink'.2.1,
        split_angle_of_removeStarPoly hbc hC hlink'.1 hlink'.2.2.1,
        split_angle_of_removeStarPoly hbc hC hlink'.2.1 hlink'.2.2.2⟩)
  · rw [Finset.disjoint_left]
    intro d hd_sub hd_B
    obtain ⟨a, b, habS, habP, rfl⟩ := mem_starBoundaryDiags_iff.mp hd_B
    have hlink' : P'.IsLinkable a b := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hsub hd_sub))
    have hrev : (b, a) ∈ P'.edges := by
      rw [removeStarPoly_edges]
      exact mem_removeStarEdges_iff.mpr (Or.inr ⟨habS, habP⟩)
    exact hlink'.not_rev_edge_mem hrev

/-- Every star decomposition `D_sub` of `removeStarPoly P S hC` lifts to a star decomposition
`D_sub ∪ starBoundaryDiags P S` of `P` whose stars are
`insert S ((removeStarPoly P S hC).starDecompStars D_sub)`. -/
theorem IsStarDecomp.liftRemoveStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D_sub : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)] [DecidableEq CyclicPolygon]
    (hD_sub : (removeStarPoly P S hC).IsStarDecomp D_sub) :
    P.IsStarDecomp (D_sub ∪ starBoundaryDiags P S) ∧
      P.starDecompStars (D_sub ∪ starBoundaryDiags P S) =
        insert S ((removeStarPoly P S hC).starDecompStars D_sub) := by
  classical
  set P' := removeStarPoly P S hC
  set D_S := starBoundaryDiags P S
  obtain ⟨hD_sub_P, _⟩ := subset_linkablePairs_of_subset_removeStarPoly hbc hC hD_sub.1
  have hD_S_P : D_S ⊆ P.linkablePairs := by
    obtain ⟨_, ⟨D₀, hD₀, hS₀⟩, _⟩ := isStarAtVertex_iff.mp hbc.isStarAtVertex
    exact (starBoundaryDiags_subset hD₀ hS₀).trans hD₀.1
  have hunion_sub : D_sub ∪ D_S ⊆ P.linkablePairs := Finset.union_subset hD_sub_P hD_S_P
  set F := insert S (P'.starDecompStars D_sub)
  have hF_star : ∀ T ∈ F, T.IsStar := by
    intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT'
    · exact hbc.isStarAtVertex.isStar
    · exact hD_sub.star_of_mem hT'
  have hF_bi : familyEdges F = P.allEdges (D_sub ∪ D_S) := by
    ext e
    have hrem_u : e ∈ removeStarEdges P S ∨ e ∈ S.edges ↔
        e ∈ P.edges ∨ e ∈ directedDiags D_S := by
      simpa only [mem_allEdges_iff] using mem_removeStarEdges_or_mem_star_edges_iff P S e
    have hdir_u := mem_directedDiags_union_iff D_sub D_S e
    have hP'_e : e ∈ P'.allEdges D_sub ↔ e ∈ removeStarEdges P S ∨ e ∈ directedDiags D_sub := by
      rw [mem_allEdges_iff, removeStarPoly_edges]
    have hfe : e ∈ familyEdges F ↔ e ∈ S.edges ∨ e ∈ P'.allEdges D_sub := by
      rw [← hD_sub.biUnion_edges, mem_familyEdges_iff, mem_familyEdges_iff]
      simp only [F, Finset.mem_insert]
      constructor
      · rintro ⟨T, rfl | hT', heT⟩
        · exact Or.inl heT
        · exact Or.inr ⟨T, hT', heT⟩
      · rintro (heS | ⟨T, hT', heT⟩)
        · exact ⟨S, Or.inl rfl, heS⟩
        · exact ⟨T, Or.inr hT', heT⟩
    rw [hfe, hP'_e, mem_allEdges_iff, hdir_u]
    constructor
    · rintro (hS | hrem | hsub)
      · rcases hrem_u.mp (Or.inr hS) with hP | hB
        · exact Or.inl hP
        · exact Or.inr (Or.inr hB)
      · rcases hrem_u.mp (Or.inl hrem) with hP | hB
        · exact Or.inl hP
        · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl hsub)
    · rintro (hP | hsub | hB)
      · rcases hrem_u.mpr (Or.inl hP) with hrem | hS
        · exact Or.inr (Or.inl hrem)
        · exact Or.inl hS
      · exact Or.inr (Or.inr hsub)
      · rcases hrem_u.mpr (Or.inr hB) with hrem | hS
        · exact Or.inr (Or.inl hrem)
        · exact Or.inl hS
  have hF_indep : AreIndependent F := by
    intro S₁ hS₁ S₂ hS₂ hne w hw₁ hw₂
    rcases Finset.mem_insert.mp hS₁ with rfl | hS₁' <;>
      rcases Finset.mem_insert.mp hS₂ with rfl | hS₂'
    · exact (hne rfl).elim
    · exact not_areOverlapped_star_removeStarPoly hbc hC hD_sub hS₂' hw₁ hw₂
    · exact fun hov ↦ not_areOverlapped_star_removeStarPoly hbc hC hD_sub hS₁' hw₂ hw₁
        (areOverlapped_symm.mp hov)
    · exact hD_sub.areIndependent S₁ hS₁' S₂ hS₂' hne w hw₁ hw₂
  exact ⟨isStarDecomp_iff_exists_independent_partition.mpr
      ⟨hunion_sub, F, hF_star, hF_bi, hF_indep⟩,
    starDecompStars_eq_of_partition hunion_sub hF_star hF_bi hF_indep⟩

/-- Removing a border-star candidate preserves maximality of a star decomposition. -/
theorem IsMaximalStarDecomp.removeStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)]
    (hD : P.IsMaximalStarDecomp D) (hS : S ∈ P.starDecompStars D) :
    (removeStarPoly P S hC).IsMaximalStarDecomp (D \ starBoundaryDiags P S) := by
  classical
  set D_S := starBoundaryDiags P S
  have hrem := (hD.1.removeStar hbc hC hS).1
  refine ⟨hrem, fun D_sub' hssub hD_sub' ↦ ?_⟩
  have hlift := (hD_sub'.liftRemoveStar hbc hC).1
  have hdisj := (subset_linkablePairs_of_subset_removeStarPoly hbc hC hD_sub'.1).2
  have hsub_D : D_S ⊆ D := starBoundaryDiags_subset hD.1 hS
  have hssub_P : D ⊂ D_sub' ∪ D_S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · rw [← Finset.sdiff_union_of_subset hsub_D]
      exact Finset.union_subset_union_left hssub.subset
    · intro heq
      obtain ⟨x, hx_sub', hx_not_sdiff⟩ := Finset.exists_of_ssubset hssub
      have hx_notB : x ∉ D_S := Finset.disjoint_left.mp hdisj hx_sub'
      have hx_D : x ∈ D := heq ▸ Finset.mem_union_left _ hx_sub'
      exact hx_not_sdiff (Finset.mem_sdiff.mpr ⟨hx_D, hx_notB⟩)
  exact hD.2 (D_sub' ∪ D_S) hssub_P hlift

/-- Lifting a maximal star decomposition of `removeStarPoly P S hC` back to `P` preserves
maximality whenever `S` belongs to some maximal star decomposition `D₀` of `P`. -/
theorem IsMaximalStarDecomp.liftRemoveStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D₀ D_sub : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)]
    (hD_sub : (removeStarPoly P S hC).IsMaximalStarDecomp D_sub)
    (hD₀ : P.IsMaximalStarDecomp D₀) (hS₀ : S ∈ P.starDecompStars D₀) :
    P.IsMaximalStarDecomp (D_sub ∪ starBoundaryDiags P S) := by
  classical
  set D_S := starBoundaryDiags P S
  have hrem₀ := hD₀.removeStar hbc hC hS₀
  have hcard_sub : D_sub.card = (D₀ \ D_S).card := by
    rw [thm_num_diagonals hD_sub, thm_num_diagonals hrem₀]
  have hdisj := (subset_linkablePairs_of_subset_removeStarPoly hbc hC hD_sub.1.1).2
  have hcard_eq : (D_sub ∪ D_S).card = D₀.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_sub,
      Finset.card_sdiff_add_card_eq_card (starBoundaryDiags_subset hD₀.1 hS₀)]
  have hlift := (hD_sub.1.liftRemoveStar hbc hC).1
  exact (isMaximalStarDecomp_iff_card_eq hlift).mpr (hcard_eq.symm ▸ thm_num_diagonals_add hD₀)

/-- Lifting a single maximal diagonal flip on `removeStarPoly P S hC` back to `P`. -/
lemma IsMaximalDiagFlip.liftRemoveStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D₀ E₁ E₂ : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)]
    (hflip : (removeStarPoly P S hC).IsMaximalDiagFlip E₁ E₂)
    (hD₀ : P.IsMaximalStarDecomp D₀) (hS₀ : S ∈ P.starDecompStars D₀) :
    P.IsMaximalDiagFlip (E₁ ∪ starBoundaryDiags P S) (E₂ ∪ starBoundaryDiags P S) := by
  set D_S := starBoundaryDiags P S
  obtain ⟨hE₁, hE₂, e, he₁, f, hf₁, hE₂_eq⟩ := hflip
  have hdisj₁ := (subset_linkablePairs_of_subset_removeStarPoly hbc hC hE₁.1.1).2
  have hdisj₂ := (subset_linkablePairs_of_subset_removeStarPoly hbc hC hE₂.1.1).2
  have hf_notB : f ∉ D_S := by
    have hf₂ : f ∈ E₂ := hE₂_eq ▸ mem_flipDiags_iff.mpr (Or.inl rfl)
    exact Finset.disjoint_left.mp hdisj₂ hf₂
  refine ⟨hE₁.liftRemoveStar hbc hC hD₀ hS₀, hE₂.liftRemoveStar hbc hC hD₀ hS₀,
    e, Finset.mem_union_left _ he₁, f, fun hf_u ↦ (Finset.mem_union.mp hf_u).elim hf₁ hf_notB, ?_⟩
  ext x
  simp only [Finset.mem_union, mem_flipDiags_iff, hE₂_eq]
  constructor
  · rintro ((rfl | ⟨hx₁, hxe⟩) | hxB)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inl hx₁, hxe⟩
    · exact Or.inr ⟨Or.inr hxB, fun hxe ↦ Finset.disjoint_left.mp hdisj₁ he₁ (hxe ▸ hxB)⟩
  · rintro (rfl | ⟨hx₁ | hxB, hxe⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨hx₁, hxe⟩)
    · exact Or.inr hxB

/-- Lifting a finite sequence of maximal diagonal flips on `removeStarPoly P S hC` back to `P`. -/
theorem DiagFlipReachable.liftRemoveStar {P : CyclicPolygon} {v : Circle} {S : CyclicPolygon}
    (hbc : P.IsBorderCandidate v S) (hC : IsCycleEdges (removeStarEdges P S))
    {D₀ E₁ E₂ : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)]
    (hreach : (removeStarPoly P S hC).DiagFlipReachable E₁ E₂)
    (hD₀ : P.IsMaximalStarDecomp D₀) (hS₀ : S ∈ P.starDecompStars D₀) :
    P.DiagFlipReachable (E₁ ∪ starBoundaryDiags P S) (E₂ ∪ starBoundaryDiags P S) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (hstep.liftRemoveStar hbc hC hD₀ hS₀)

end BorderStarRemovalDecomp

section MainTheorem

/-- **Theorem (`thm_star_decomposition`)**: Any two maximal star decompositions `D₁` and `D₂` of
a common cyclic polygon `P` can be transformed into each other by a finite sequence of maximal
diagonal flips. -/
theorem thm_star_decomposition {P : CyclicPolygon} {D₁ D₂ : Finset (Sym2 Circle)}
    (hD₁ : P.IsMaximalStarDecomp D₁) (hD₂ : P.IsMaximalStarDecomp D₂) :
    P.DiagFlipReachable D₁ D₂ := by
  classical
  suffices hmain : ∀ n : ℕ, ∀ (Q : CyclicPolygon) (E₁ E₂ : Finset (Sym2 Circle)),
      Q.vertices.card = n → Q.IsMaximalStarDecomp E₁ → Q.IsMaximalStarDecomp E₂ →
      Q.DiagFlipReachable E₁ E₂ from hmain P.vertices.card P D₁ D₂ rfl hD₁ hD₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q E₁ E₂ hcard hE₁ hE₂
    obtain ⟨u, v, hmin⟩ := exists_minimalEdge Q
    obtain ⟨E₁', S₁, hE₁', hreach₁, hS₁_mem, hS₁_bs⟩ := prop_yield_border_star hE₁ hmin
    obtain ⟨E₂', S₂, hE₂', hreach₂, hS₂_mem, hS₂_bs⟩ := prop_yield_border_star hE₂ hmin
    have hS_eq : S₁ = S₂ := hS₁_bs.unique hS₂_bs
    subst hS_eq
    rcases (removeStarEdges Q S₁).eq_empty_or_nonempty with hempty | hne
    · have hQ_eq : S₁ = Q := eq_of_removeStarEdges_eq_empty hempty
      have hQ_star : Q.IsStar := hQ_eq ▸ hE₁'.1.star_of_mem hS₁_mem
      have hlink0 : Q.linkablePairs = ∅ := hQ_star.linkablePairs_eq_empty
      have h1_empty : E₁' = ∅ := Finset.subset_empty.mp (hlink0 ▸ hE₁'.1.1)
      have h2_empty : E₂' = ∅ := Finset.subset_empty.mp (hlink0 ▸ hE₂'.1.1)
      have hEq : E₁' = E₂' := h1_empty.trans h2_empty.symm
      exact hreach₁.trans (hEq ▸ hreach₂.symm)
    · have hbc : Q.IsBorderCandidate v S₁ := hS₁_bs.isBorderCandidate
      have hC : IsCycleEdges (removeStarEdges Q S₁) := isCycleEdges_removeStarEdges hbc hne
      set Q' := removeStarPoly Q S₁ hC
      set D_S := starBoundaryDiags Q S₁
      have hlt : Q'.vertices.card < n := hcard ▸ card_removeStarVertices_lt hbc
      have hE₁'' : Q'.IsMaximalStarDecomp (E₁' \ D_S) := hE₁'.removeStar hbc hC hS₁_mem
      have hE₂'' : Q'.IsMaximalStarDecomp (E₂' \ D_S) := hE₂'.removeStar hbc hC hS₂_mem
      have hreach_sub : Q'.DiagFlipReachable (E₁' \ D_S) (E₂' \ D_S) :=
        ih Q'.vertices.card hlt Q' (E₁' \ D_S) (E₂' \ D_S) rfl hE₁'' hE₂''
      have hreach_lift : Q.DiagFlipReachable ((E₁' \ D_S) ∪ D_S) ((E₂' \ D_S) ∪ D_S) :=
        hreach_sub.liftRemoveStar hbc hC hE₁' hS₁_mem
      rw [Finset.sdiff_union_of_subset (starBoundaryDiags_subset hE₁'.1 hS₁_mem),
        Finset.sdiff_union_of_subset (starBoundaryDiags_subset hE₂'.1 hS₂_mem)] at hreach_lift
      exact hreach₁.trans (hreach_lift.trans hreach₂.symm)

end MainTheorem

end CyclicPolygon

end Papers.arxiv_2601_14585
