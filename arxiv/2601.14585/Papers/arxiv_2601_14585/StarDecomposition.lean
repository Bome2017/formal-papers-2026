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

public import Papers.arxiv_2601_14585.CyclicPolygon
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Max

/-!
# Star Decompositions, Next-Edge Orbits, Independence, and Star Count

Formalization of subdivided cyclic polygons $P(V, E, D)$, the next-edge bijection
$f_{\mathrm{next}}$, cycle and star decompositions, maximal star decompositions, diagonal flips,
mutual angle independence (`AreOverlapped`, `AreIndependent`), Lemma `la_num_stars`, and the
rotation-number sum identity from Sections 1–2 of Tomoki Nakamigawa, *Star Decompositions of a
Cyclic Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon.directedDiags`, `CyclicPolygon.allEdges`:
  the doubled directed diagonal set $\tilde{D}$ and total edge set $E \cup \tilde{D}$ of a
  subdivided cyclic polygon $P(V, E, D)$.
- `CyclicPolygon.fNext`, `CyclicPolygon.fPrev`, `CyclicPolygon.fNext_spec`,
  `CyclicPolygon.fNext_bijOn`:
  the next-edge bijection $f_{\mathrm{next}} : E \cup \tilde{D} \to E \cup \tilde{D}$ and its
  two-sided inverse.
- `CyclicPolygon.orbit`, `CyclicPolygon.edgeVertices`, `CyclicPolygon.IsCycleEdges`,
  `CyclicPolygon.cycleOfEdges`, `CyclicPolygon.IsStarDecomp`, `CyclicPolygon.starDecompStars`,
  `CyclicPolygon.IsMaximalStarDecomp`, `CyclicPolygon.IsDiagFlip`,
  `CyclicPolygon.IsMaximalDiagFlip`, `CyclicPolygon.DiagFlipReachable`:
  orbit decompositions, star decompositions, maximality, and diagonal flips.
- `CyclicPolygon.AreOverlapped`, `CyclicPolygon.AreIndependent`,
  `CyclicPolygon.isStarDecomp_iff_exists_independent_partition`:
  angle overlap, independent families of cyclic polygons, and equivalence between star
  decompositions and independent star partitions of $E \cup \tilde{D}$.
- `CyclicPolygon.IsKStar.transitive_next`, `CyclicPolygon.la_num_stars`,
  `CyclicPolygon.sum_rotationNumber_starDecompStars`:
  single-cycle transitivity of stars, Lemma `la_num_stars` (`|\mathcal{S}| = n - 2r`), and the
  sum of star rotation numbers (`\sum r(S) = |D| + r(P)`).

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Sections 1–2):
  - $\tilde{D}$, $P(V, E, D)$, $f_{\mathrm{next}}$, cycle decomposition, star decomposition,
    maximal star decomposition, diagonal flip:
    `CyclicPolygon.directedDiags`, `CyclicPolygon.allEdges`, `CyclicPolygon.fNext`,
    `CyclicPolygon.IsStarDecomp`, `CyclicPolygon.starDecompStars`,
    `CyclicPolygon.IsMaximalStarDecomp`, `CyclicPolygon.IsDiagFlip`,
    `CyclicPolygon.IsMaximalDiagFlip`.
  - Lemma \ref{la_num_stars}: `CyclicPolygon.la_num_stars`.
  - Overlapped angles and independent families of cyclic polygons:
    `CyclicPolygon.AreOverlapped`, `CyclicPolygon.AreIndependent`,
    `CyclicPolygon.IsStarDecomp.areIndependent`.

## Formalization notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section DirectedDiagsAndFNext

/-- The doubled directed edge set `D̃ := {uv, vu | {u, v} ∈ D, u ≠ v}` of an undirected diagonal
set `D`. -/
noncomputable def directedDiags (D : Finset (Sym2 Circle)) : Finset (Circle × Circle) := by
  classical
  exact (D.biUnion fun d ↦ {d.out, (d.out.2, d.out.1)}).filter fun e ↦ e.1 ≠ e.2

@[simp, grind =]
lemma mem_directedDiags_iff {D : Finset (Sym2 Circle)} {e : Circle × Circle} :
    e ∈ directedDiags D ↔ s(e.1, e.2) ∈ D ∧ e.1 ≠ e.2 := by
  classical
  change e ∈ (D.biUnion fun d ↦ {d.out, (d.out.2, d.out.1)}).filter (fun e ↦ e.1 ≠ e.2) ↔ _
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨d, hd, he⟩, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    have hs : s(e.1, e.2) = d := by
      rcases he with h1 | h2
      · rw [h1]; exact Quot.out_eq d
      · rw [h2, Sym2.eq_swap]; exact Quot.out_eq d
    exact ⟨hs ▸ hd, hne⟩
  · rintro ⟨hs, hne⟩
    refine ⟨⟨s(e.1, e.2), hs, ?_⟩, hne⟩
    have h := Sym2.eq_iff.mp (Quot.out_eq s(e.1, e.2))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma mem_directedDiags_of_subset {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {u v : Circle} :
    (u, v) ∈ directedDiags D ↔ s(u, v) ∈ D := by
  rw [mem_directedDiags_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD h))).ne

lemma mem_directedDiags_symm {D : Finset (Sym2 Circle)} {u v : Circle} :
    (u, v) ∈ directedDiags D → (v, u) ∈ directedDiags D := by
  rw [mem_directedDiags_iff, mem_directedDiags_iff, Sym2.eq_swap]
  exact fun ⟨h, hne⟩ ↦ ⟨h, hne.symm⟩

lemma card_directedDiags_of_subset {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) : (directedDiags D).card = 2 * D.card := by
  classical
  have hinj : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' →
      Disjoint ({d.out, (d.out.2, d.out.1)} : Finset (Circle × Circle))
        {d'.out, (d'.out.2, d'.out.1)} := by
    intro d hd d' hd' hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hs1 : s(x.1, x.2) = d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Quot.out_eq d
      · rw [Sym2.eq_swap]; exact Quot.out_eq d
    have hs2 : s(x.1, x.2) = d' := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl
      · exact Quot.out_eq d'
      · rw [Sym2.eq_swap]; exact Quot.out_eq d'
    exact hne (hs1.symm.trans hs2)
  have heq : directedDiags D = D.biUnion fun d ↦ {d.out, (d.out.2, d.out.1)} := by
    ext e
    simp only [mem_directedDiags_iff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hs, _⟩
      refine ⟨s(e.1, e.2), hs, ?_⟩
      rcases Sym2.eq_iff.mp (Quot.out_eq s(e.1, e.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1.symm h2.symm)
      · exact Or.inr (Prod.ext h2.symm h1.symm)
    · rintro ⟨d, hd, h⟩
      have hs : s(e.1, e.2) = d := by
        rcases h with h1 | h2
        · rw [h1]; exact Quot.out_eq d
        · rw [h2, Sym2.eq_swap]; exact Quot.out_eq d
      refine ⟨hs ▸ hd, ?_⟩
      have hd_diag := mem_linkablePairs_iff.mp (hD (hs ▸ hd))
      exact (isDiag_mk_iff.mp hd_diag).ne
  rw [heq, Finset.card_biUnion (fun d hd d' hd' hne ↦ hinj d hd d' hd' hne)]
  have htwo : ∀ d ∈ D, ({d.out, (d.out.2, d.out.1)} : Finset (Circle × Circle)).card = 2 := by
    intro d hd
    have hnd := (mem_linkablePairs_iff.mp (hD hd)).not_diag
    have hne : d.out ≠ (d.out.2, d.out.1) := by
      intro h
      apply hnd
      rw [← Quot.out_eq d]
      exact Sym2.mk_isDiag_iff.mpr (Prod.ext_iff.mp h).1
    exact Finset.card_pair hne
  rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The edge set `E(P) ∪ D̃` of the subdivided cyclic polygon `P(V, E, D)`. -/
noncomputable def allEdges (P : CyclicPolygon) (D : Finset (Sym2 Circle)) :
    Finset (Circle × Circle) := by
  classical
  exact P.edges ∪ directedDiags D

@[simp, grind =]
lemma mem_allEdges_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {e : Circle × Circle} :
    e ∈ P.allEdges D ↔ e ∈ P.edges ∨ e ∈ directedDiags D := by
  classical
  change e ∈ P.edges ∪ directedDiags D ↔ _
  exact Finset.mem_union

lemma disjoint_edges_directedDiags {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) : Disjoint P.edges (directedDiags D) := by
  rw [Finset.disjoint_left]
  intro ⟨u, v⟩ huv hdiag
  have hs := (mem_directedDiags_of_subset hD).mp hdiag
  have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD hs))
  exact hlink.not_edge_mem huv

lemma card_allEdges {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs) :
    (P.allEdges D).card = P.edges.card + 2 * D.card := by
  classical
  change (P.edges ∪ directedDiags D).card = _
  rw [Finset.card_union_of_disjoint (disjoint_edges_directedDiags hD),
    card_directedDiags_of_subset hD]

lemma sum_allEdges {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {α : Type*} [AddCommMonoid α]
    (hD : D ⊆ P.linkablePairs) (g : Circle × Circle → α) :
    ∑ e ∈ P.allEdges D, g e = ∑ e ∈ P.edges, g e + ∑ e ∈ directedDiags D, g e := by
  classical
  change ∑ e ∈ P.edges ∪ directedDiags D, g e = _
  exact Finset.sum_union (disjoint_edges_directedDiags hD)

lemma mem_vertices_of_mem_allEdges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {u v : Circle} (huv : (u, v) ∈ P.allEdges D) :
    u ∈ P.vertices ∧ v ∈ P.vertices := by
  rcases mem_allEdges_iff.mp huv with h | h
  · exact P.edges_subset _ h
  · have hs := (mem_directedDiags_of_subset hD).mp h
    have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD hs))
    exact ⟨hlink.1, hlink.2.1⟩

private lemma outNeighbor_angle_mem_Ico {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {v w : Circle} (hv : v ∈ P.vertices)
    (hvw : (v, w) ∈ P.allEdges D) :
    Circle.angleDiff v (P.next v) ≤ Circle.angleDiff v w ∧
      Circle.angleDiff v w < Circle.angleDiff v (P.prev v) := by
  have htr := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hv).rotate
  rcases mem_allEdges_iff.mp hvw with h | h
  · rw [eq_next_of_edge_mem h]
    exact ⟨le_rfl, htr.2⟩
  · have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
      (hD ((mem_directedDiags_of_subset hD).mp h)))
    have hmem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr.2).mp hlink.2.2.1
    exact ⟨hmem.1.le, hmem.2⟩

private lemma inNeighbor_angle_mem_Ioc {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {u v : Circle} (hv : v ∈ P.vertices)
    (huv : (u, v) ∈ P.allEdges D) :
    Circle.angleDiff v (P.next v) < Circle.angleDiff v u ∧
      Circle.angleDiff v u ≤ Circle.angleDiff v (P.prev v) := by
  have htr := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hv).rotate
  rcases mem_allEdges_iff.mp huv with h | h
  · rw [eq_prev_of_edge_mem h]
    exact ⟨htr.2, le_rfl⟩
  · have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
      (hD ((mem_directedDiags_of_subset hD).mp h)))
    have hmem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr.2).mp hlink.symm.2.2.1
    exact ⟨hmem.1, hmem.2.le⟩

/-- Candidate outgoing endpoints from `v` strictly preceding `u` in counterclockwise angle around
`v`. -/
noncomputable def fNextCands (P : CyclicPolygon) (D : Finset (Sym2 Circle))
    (u v : Circle) : Finset Circle := by
  classical
  exact (P.vertices.filter fun w ↦ (v, w) ∈ P.allEdges D).filter
    fun w ↦ Circle.angleDiff v w < Circle.angleDiff v u

@[simp, grind =]
lemma mem_fNextCands_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {u v w : Circle} :
    w ∈ fNextCands P D u v ↔
      w ∈ P.vertices ∧ (v, w) ∈ P.allEdges D ∧ Circle.angleDiff v w < Circle.angleDiff v u := by
  classical
  change w ∈ ((P.vertices.filter fun w ↦ (v, w) ∈ P.allEdges D).filter
    fun w ↦ Circle.angleDiff v w < Circle.angleDiff v u) ↔ _
  simp [and_assoc]

/-- Candidate incoming endpoints to `v` strictly following `w` in counterclockwise angle around
`v`. -/
noncomputable def fPrevCands (P : CyclicPolygon) (D : Finset (Sym2 Circle))
    (v w : Circle) : Finset Circle := by
  classical
  exact (P.vertices.filter fun u ↦ (u, v) ∈ P.allEdges D).filter
    fun u ↦ Circle.angleDiff v w < Circle.angleDiff v u

@[simp, grind =]
lemma mem_fPrevCands_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {u v w : Circle} :
    u ∈ fPrevCands P D v w ↔
      u ∈ P.vertices ∧ (u, v) ∈ P.allEdges D ∧ Circle.angleDiff v w < Circle.angleDiff v u := by
  classical
  change u ∈ ((P.vertices.filter fun u ↦ (u, v) ∈ P.allEdges D).filter
    fun u ↦ Circle.angleDiff v w < Circle.angleDiff v u) ↔ _
  simp [and_assoc]

/-- The next-edge function `f_next : E ∪ D̃ → E ∪ D̃` of a subdivided cyclic polygon `P(V, E, D)`:
for `uv ∈ E ∪ D̃`, `fNext P D (u, v) = (v, w)` where `w` turns strictly anticlockwise from `uv`
and no diagonal of `D` splits `∠ u v w`. -/
noncomputable def fNext (P : CyclicPolygon) (D : Finset (Sym2 Circle)) (e : Circle × Circle) :
    Circle × Circle := by
  classical
  exact if h : (fNextCands P D e.1 e.2).Nonempty then
    (e.2, (Finset.exists_max_image (fNextCands P D e.1 e.2) (Circle.angleDiff e.2) h).choose)
  else e

/-- The inverse previous-edge function `f_prev : E ∪ D̃ → E ∪ D̃` of `P(V, E, D)`. -/
noncomputable def fPrev (P : CyclicPolygon) (D : Finset (Sym2 Circle)) (e : Circle × Circle) :
    Circle × Circle := by
  classical
  exact if h : (fPrevCands P D e.1 e.2).Nonempty then
    ((Finset.exists_min_image (fPrevCands P D e.1 e.2) (Circle.angleDiff e.1) h).choose, e.1)
  else e

private lemma existsUnique_fNext {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {u v : Circle} (huv : (u, v) ∈ P.allEdges D) :
    ∃! w : Circle, (v, w) ∈ P.allEdges D ∧ Circle.IsStrictCyclicTriple u v w ∧
      ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w x u := by
  have hv : v ∈ P.vertices := (mem_vertices_of_mem_allEdges hD huv).2
  have hu_ang := inNeighbor_angle_mem_Ioc hD hv huv
  have hnext_mem : P.next v ∈ fNextCands P D u v :=
    mem_fNextCands_iff.mpr ⟨P.next_mem hv, mem_allEdges_iff.mpr (Or.inl (P.next_edge_mem hv)),
      hu_ang.1⟩
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    Finset.exists_max_image (fNextCands P D u v) (Circle.angleDiff v) ⟨P.next v, hnext_mem⟩
  obtain ⟨_, hw₀_edge, hw₀_lt⟩ := mem_fNextCands_iff.mp hw₀_mem
  have hw₀_pos : 0 < Circle.angleDiff v w₀ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (P.prev_vertex_next_isStrictCyclicTriple hv).rotate).1.trans_le
      (outNeighbor_angle_mem_Ico hD hv hw₀_edge).1
  have hw₀_tr : Circle.IsStrictCyclicTriple u v w₀ :=
    ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr ⟨hw₀_pos, hw₀_lt⟩).rotate.rotate
  have hw₀_nosplit : ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w₀ x u := by
    intro x hxD htr
    have hx_mem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hw₀_lt).mp htr
    have hx_link := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD hxD))
    have hx_cand : x ∈ fNextCands P D u v :=
      mem_fNextCands_iff.mpr ⟨hx_link.2.1,
        mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD).mpr hxD)), hx_mem.2⟩
    linarith [hw₀_max x hx_cand, hx_mem.1]
  refine ⟨w₀, ⟨hw₀_edge, hw₀_tr, hw₀_nosplit⟩, ?_⟩
  intro w ⟨hw_edge, hw_tr, hw_nosplit⟩
  by_contra hne
  have hw_lt : Circle.angleDiff v w < Circle.angleDiff v u :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hw_tr.rotate).2
  rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hne) with hlt | hgt
  · have hw₀_diag : s(v, w₀) ∈ D := by
      rcases mem_allEdges_iff.mp hw₀_edge with h | h
      · have hw_ang := outNeighbor_angle_mem_Ico hD hv hw_edge
        rw [eq_next_of_edge_mem h] at hlt
        linarith
      · exact (mem_directedDiags_of_subset hD).mp h
    exact hw_nosplit w₀ hw₀_diag
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hw_lt).mpr ⟨hlt, hw₀_lt⟩)
  · have hw_diag : s(v, w) ∈ D := by
      rcases mem_allEdges_iff.mp hw_edge with h | h
      · have hw₀_ang := outNeighbor_angle_mem_Ico hD hv hw₀_edge
        rw [eq_next_of_edge_mem h] at hgt
        linarith
      · exact (mem_directedDiags_of_subset hD).mp h
    exact hw₀_nosplit w hw_diag
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hw₀_lt).mpr ⟨hgt, hw_lt⟩)

/-- Specification of `fNext`: for `(u, v) ∈ P.allEdges D`, `P.fNext D (u, v)` is an outgoing edge
`(v, w) ∈ P.allEdges D` turning strictly anticlockwise (`u, v, w`) such that no diagonal of `D`
splits `∠ u v w` via `w, x, u`. -/
theorem fNext_spec {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {u v : Circle} (huv : (u, v) ∈ P.allEdges D) :
    (P.fNext D (u, v)).1 = v ∧
      P.fNext D (u, v) ∈ P.allEdges D ∧
      Circle.IsStrictCyclicTriple u v (P.fNext D (u, v)).2 ∧
      ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple (P.fNext D (u, v)).2 x u := by
  have hv : v ∈ P.vertices := (mem_vertices_of_mem_allEdges hD huv).2
  have hu_ang := inNeighbor_angle_mem_Ioc hD hv huv
  have hnext_mem : P.next v ∈ fNextCands P D u v :=
    mem_fNextCands_iff.mpr ⟨P.next_mem hv, mem_allEdges_iff.mpr (Or.inl (P.next_edge_mem hv)),
      hu_ang.1⟩
  have hne : (fNextCands P D u v).Nonempty := ⟨P.next v, hnext_mem⟩
  have hdef : P.fNext D (u, v) =
      (v, (Finset.exists_max_image (fNextCands P D u v) (Circle.angleDiff v) hne).choose) := by
    dsimp only [fNext]
    split_ifs
    rfl
  set w₀ := (Finset.exists_max_image (fNextCands P D u v) (Circle.angleDiff v) hne).choose
  have hw₀_mem :=
    (Finset.exists_max_image (fNextCands P D u v) (Circle.angleDiff v) hne).choose_spec.1
  have hw₀_max :=
    (Finset.exists_max_image (fNextCands P D u v) (Circle.angleDiff v) hne).choose_spec.2
  obtain ⟨_, hw₀_edge, hw₀_lt⟩ := mem_fNextCands_iff.mp hw₀_mem
  have hw₀_pos : 0 < Circle.angleDiff v w₀ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (P.prev_vertex_next_isStrictCyclicTriple hv).rotate).1.trans_le
      (outNeighbor_angle_mem_Ico hD hv hw₀_edge).1
  have hw₀_tr : Circle.IsStrictCyclicTriple u v w₀ :=
    ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr ⟨hw₀_pos, hw₀_lt⟩).rotate.rotate
  have hw₀_nosplit : ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w₀ x u := by
    intro x hxD htr
    have hx_mem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hw₀_lt).mp htr
    have hx_link := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD hxD))
    have hx_cand : x ∈ fNextCands P D u v :=
      mem_fNextCands_iff.mpr ⟨hx_link.2.1,
        mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD).mpr hxD)), hx_mem.2⟩
    linarith [hw₀_max x hx_cand, hx_mem.1]
  rw [hdef]
  exact ⟨rfl, hw₀_edge, hw₀_tr, hw₀_nosplit⟩

theorem fNext_eq_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {u v w : Circle} (huv : (u, v) ∈ P.allEdges D) :
    P.fNext D (u, v) = (v, w) ↔
      (v, w) ∈ P.allEdges D ∧ Circle.IsStrictCyclicTriple u v w ∧
        ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w x u := by
  have hspec := fNext_spec hD huv
  have hfst : P.fNext D (u, v) = (v, (P.fNext D (u, v)).2) := Prod.ext hspec.1 rfl
  have hw_spec := hspec.2
  rw [hfst] at hw_spec
  constructor
  · intro heq
    rw [heq] at hspec
    exact hspec.2
  · intro hw
    have heq_snd : (P.fNext D (u, v)).2 = w := (existsUnique_fNext hD huv).unique hw_spec hw
    exact Prod.ext hspec.1 heq_snd

/-- Specification of `fPrev`: for `(v, w) ∈ P.allEdges D`, `P.fPrev D (v, w)` is an incoming edge
`(u, v) ∈ P.allEdges D` turning strictly anticlockwise (`u, v, w`) such that no diagonal of `D`
splits `∠ u v w` via `w, x, u`. -/
theorem fPrev_spec {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {v w : Circle} (hvw : (v, w) ∈ P.allEdges D) :
    (P.fPrev D (v, w)).2 = v ∧
      P.fPrev D (v, w) ∈ P.allEdges D ∧
      Circle.IsStrictCyclicTriple (P.fPrev D (v, w)).1 v w ∧
      ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w x (P.fPrev D (v, w)).1 := by
  have hv : v ∈ P.vertices := (mem_vertices_of_mem_allEdges hD hvw).1
  have hw_ang := outNeighbor_angle_mem_Ico hD hv hvw
  have hprev_mem : P.prev v ∈ fPrevCands P D v w :=
    mem_fPrevCands_iff.mpr ⟨P.prev_mem hv, mem_allEdges_iff.mpr (Or.inl (P.prev_edge_mem hv)),
      hw_ang.2⟩
  have hne : (fPrevCands P D v w).Nonempty := ⟨P.prev v, hprev_mem⟩
  have hdef : P.fPrev D (v, w) =
      ((Finset.exists_min_image (fPrevCands P D v w) (Circle.angleDiff v) hne).choose, v) := by
    dsimp only [fPrev]
    split_ifs
    rfl
  set u₀ := (Finset.exists_min_image (fPrevCands P D v w) (Circle.angleDiff v) hne).choose
  have hu₀_mem :=
    (Finset.exists_min_image (fPrevCands P D v w) (Circle.angleDiff v) hne).choose_spec.1
  have hu₀_min :=
    (Finset.exists_min_image (fPrevCands P D v w) (Circle.angleDiff v) hne).choose_spec.2
  obtain ⟨_, hu₀_edge, hu₀_gt⟩ := mem_fPrevCands_iff.mp hu₀_mem
  have hw_pos : 0 < Circle.angleDiff v w :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (P.prev_vertex_next_isStrictCyclicTriple hv).rotate).1.trans_le hw_ang.1
  have hu₀_tr : Circle.IsStrictCyclicTriple u₀ v w :=
    ((Circle.isStrictCyclicTriple_iff_angleDiff_lt).mpr ⟨hw_pos, hu₀_gt⟩).rotate.rotate
  have hu₀_nosplit : ∀ x : Circle, s(v, x) ∈ D → ¬ Circle.IsStrictCyclicTriple w x u₀ := by
    intro x hxD htr
    have hx_mem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hu₀_gt).mp htr
    have hx_link := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD hxD))
    have hx_cand : x ∈ fPrevCands P D v w :=
      mem_fPrevCands_iff.mpr ⟨hx_link.2.1, mem_allEdges_iff.mpr
        (Or.inr ((mem_directedDiags_of_subset hD).mpr (by rw [Sym2.eq_swap]; exact hxD))),
        hx_mem.1⟩
    linarith [hu₀_min x hx_cand, hx_mem.2]
  rw [hdef]
  exact ⟨rfl, hu₀_edge, hu₀_tr, hu₀_nosplit⟩

lemma fPrev_fNext {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e : Circle × Circle} (he : e ∈ P.allEdges D) :
    P.fPrev D (P.fNext D e) = e := by
  rcases e with ⟨u, v⟩
  obtain ⟨h1, hnext_edge, htr, hnosplit⟩ := fNext_spec hD he
  set w := (P.fNext D (u, v)).2
  have hnext_eq : P.fNext D (u, v) = (v, w) := Prod.ext h1 rfl
  rw [hnext_eq] at hnext_edge ⊢
  obtain ⟨hp2, hp_edge, hp_tr, hp_nosplit⟩ := fPrev_spec hD hnext_edge
  set u' := (P.fPrev D (v, w)).1
  have hprev_eq : P.fPrev D (v, w) = (u', v) := Prod.ext rfl hp2
  rw [hprev_eq] at hp_edge
  have hv : v ∈ P.vertices := (mem_vertices_of_mem_allEdges hD he).2
  have hu'_eq : u' = u := by
    by_contra hne
    have hwu : Circle.angleDiff v w < Circle.angleDiff v u :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
    have hwu' : Circle.angleDiff v w < Circle.angleDiff v u' :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hp_tr.rotate).2
    rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hne) with hu'_lt | hu_lt
    · have hu'_diag : s(v, u') ∈ D := by
        rcases mem_allEdges_iff.mp hp_edge with h | h
        · have hu_ang := inNeighbor_angle_mem_Ioc hD hv he
          rw [eq_prev_of_edge_mem h] at hu'_lt
          linarith
        · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD).mp h
      exact hnosplit u' hu'_diag
        ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hwu).mpr ⟨hwu', hu'_lt⟩)
    · have hu_diag : s(v, u) ∈ D := by
        rcases mem_allEdges_iff.mp he with h | h
        · have hu'_ang := inNeighbor_angle_mem_Ioc hD hv hp_edge
          rw [eq_prev_of_edge_mem h] at hu_lt
          linarith
        · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD).mp h
      exact hp_nosplit u hu_diag
        ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hwu').mpr ⟨hwu, hu_lt⟩)
  exact Prod.ext hu'_eq hp2

lemma fNext_fPrev {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e : Circle × Circle} (he : e ∈ P.allEdges D) :
    P.fNext D (P.fPrev D e) = e := by
  rcases e with ⟨v, w⟩
  obtain ⟨h2, hp_edge, hp_tr, hp_nosplit⟩ := fPrev_spec hD he
  set u := (P.fPrev D (v, w)).1
  have hprev_eq : P.fPrev D (v, w) = (u, v) := Prod.ext rfl h2
  rw [hprev_eq] at hp_edge ⊢
  exact (fNext_eq_iff hD hp_edge).mpr ⟨he, hp_tr, hp_nosplit⟩

/-- `fNext P D` restricts to a bijection on `P.allEdges D`. -/
theorem fNext_bijOn {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs) :
    Set.BijOn (P.fNext D) (P.allEdges D) (P.allEdges D) := by
  refine ⟨fun e he ↦ (fNext_spec hD he).2.1, ?_, ?_⟩
  · intro e₁ he₁ e₂ he₂ heq
    calc
      e₁ = P.fPrev D (P.fNext D e₁) := (fPrev_fNext hD he₁).symm
      _ = P.fPrev D (P.fNext D e₂) := congrArg (P.fPrev D) heq
      _ = e₂ := fPrev_fNext hD he₂
  · intro e he
    exact ⟨P.fPrev D e, (fPrev_spec hD he).2.1, fNext_fPrev hD he⟩

end DirectedDiagsAndFNext

section OrbitsAndStarDecomp

/-- The `fNext`-orbit of an edge `e` inside `P.allEdges D`. -/
noncomputable def orbit (P : CyclicPolygon) (D : Finset (Sym2 Circle)) (e : Circle × Circle) :
    Finset (Circle × Circle) := by
  classical
  exact (P.allEdges D).filter fun e' ↦ ∃ n : ℕ, (P.fNext D)^[n] e = e'

@[simp, grind =]
lemma mem_orbit_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {e e' : Circle × Circle} :
    e' ∈ P.orbit D e ↔ e' ∈ P.allEdges D ∧ ∃ n : ℕ, (P.fNext D)^[n] e = e' := by
  classical
  change e' ∈ (P.allEdges D).filter (fun e' ↦ ∃ n : ℕ, (P.fNext D)^[n] e = e') ↔ _
  simp

lemma mem_orbit_self {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {e : Circle × Circle}
    (he : e ∈ P.allEdges D) : e ∈ P.orbit D e :=
  mem_orbit_iff.mpr ⟨he, 0, rfl⟩

lemma fNext_mem_orbit {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e e' : Circle × Circle} (he' : e' ∈ P.orbit D e) :
    P.fNext D e' ∈ P.orbit D e := by
  obtain ⟨he'_all, n, hn⟩ := mem_orbit_iff.mp he'
  refine mem_orbit_iff.mpr ⟨(fNext_bijOn hD).mapsTo he'_all, n + 1, ?_⟩
  rw [Function.iterate_succ_apply', hn]

lemma orbit_periodic {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e : Circle × Circle} (he : e ∈ P.allEdges D) :
    ∃ p : ℕ, 0 < p ∧ (P.fNext D)^[p] e = e := by
  have hmaps : ∀ n : ℕ, (P.fNext D)^[n] e ∈ P.allEdges D := by
    intro n
    induction n with
    | zero => simpa using he
    | succ k ih => rw [Function.iterate_succ_apply']; exact (fNext_bijOn hD).mapsTo ih
  have hinj : ¬ Function.Injective (fun n : ℕ ↦ (⟨(P.fNext D)^[n] e, hmaps n⟩ : P.allEdges D)) :=
    not_injective_infinite_finite _
  simp only [Function.Injective, not_forall, Subtype.ext_iff] at hinj
  obtain ⟨i, j, hij, hne⟩ := hinj
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hdiff : (P.fNext D)^[j - i] ((P.fNext D)^[i] e) = (P.fNext D)^[i] e := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hij]
  have hiter_inj : Function.Injective (fun x : {y : Circle × Circle // y ∈ P.allEdges D} ↦
      (⟨P.fNext D x.1, (fNext_bijOn hD).mapsTo x.2⟩ : P.allEdges D)) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact Subtype.ext ((fNext_bijOn hD).injOn hx hy (Subtype.ext_iff.mp hxy))
  have hit_eq : ∀ (n : ℕ) (x : P.allEdges D),
      ((fun z : P.allEdges D ↦ (⟨P.fNext D z.1, (fNext_bijOn hD).mapsTo z.2⟩ :
        P.allEdges D))^[n] x).1 = (P.fNext D)^[n] x.1 := by
    intro n x
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have heq : (⟨(P.fNext D)^[j - i] e, hmaps (j - i)⟩ : P.allEdges D) = ⟨e, he⟩ := by
    apply hiter_inj.iterate i
    apply Subtype.ext
    rw [hit_eq, hit_eq, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hdiff]
  exact ⟨j - i, Nat.sub_pos_of_lt hlt, Subtype.ext_iff.mp heq⟩

lemma orbit_eq_of_mem {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e₁ e₂ : Circle × Circle} (he₁ : e₁ ∈ P.allEdges D) (hmem : e₂ ∈ P.orbit D e₁) :
    P.orbit D e₂ = P.orbit D e₁ := by
  obtain ⟨he₂, n, hn⟩ := mem_orbit_iff.mp hmem
  obtain ⟨p, hp, hper⟩ := orbit_periodic hD he₁
  ext x
  simp only [mem_orbit_iff]
  refine ⟨fun ⟨hx, m, hm⟩ ↦ ⟨hx, m + n, ?_⟩, fun ⟨hx, m, hm⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [Function.iterate_add_apply, hn, hm]
  · refine ⟨(n + 1) * p - n + m, ?_⟩
    have hmul : (P.fNext D)^[(n + 1) * p] e₁ = e₁ := by
      have haux : ∀ k : ℕ, (P.fNext D)^[k * p] e₁ = e₁ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      exact haux (n + 1)
    have hle : n ≤ (n + 1) * p := by nlinarith
    rw [add_comm ((n + 1) * p - n) m, Function.iterate_add_apply, ← hn,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show m + ((n + 1) * p - n) + n = m + (n + 1) * p from by omega,
      Function.iterate_add_apply, hmul, hm]

lemma orbit_disjoint_or_eq {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : D ⊆ P.linkablePairs)
    {e₁ e₂ : Circle × Circle} (he₁ : e₁ ∈ P.allEdges D) (he₂ : e₂ ∈ P.allEdges D) :
    P.orbit D e₁ = P.orbit D e₂ ∨ Disjoint (P.orbit D e₁) (P.orbit D e₂) := by
  by_cases hdisj : Disjoint (P.orbit D e₁) (P.orbit D e₂)
  · exact Or.inr hdisj
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hx1, hx2⟩ := hdisj
    exact Or.inl ((orbit_eq_of_mem hD he₁ hx1).symm.trans (orbit_eq_of_mem hD he₂ hx2))

/-- The vertex set `C.image Prod.fst` spanned by a finite set of directed edges `C`. -/
noncomputable def edgeVertices (C : Finset (Circle × Circle)) : Finset Circle := by
  classical
  exact C.image Prod.fst

@[simp, grind =]
lemma mem_edgeVertices_iff {C : Finset (Circle × Circle)} {v : Circle} :
    v ∈ edgeVertices C ↔ ∃ w : Circle, (v, w) ∈ C := by
  classical
  change v ∈ C.image Prod.fst ↔ _
  simp [Finset.mem_image]

lemma edgeVertices_edges_eq (S : CyclicPolygon) : edgeVertices S.edges = S.vertices := by
  ext v
  rw [mem_edgeVertices_iff]
  exact ⟨fun ⟨w, hw⟩ ↦ (S.edges_subset _ hw).1, fun hv ↦ ⟨S.next v, S.next_edge_mem hv⟩⟩

/-- Predicate asserting that a finite set `C` of directed edges forms a valid cyclic polygon
with vertex set `edgeVertices C`. -/
def IsCycleEdges (C : Finset (Circle × Circle)) : Prop :=
  C.Nonempty ∧
    (∀ e ∈ C, e.2 ∈ edgeVertices C) ∧
    (∀ v ∈ edgeVertices C, ∃! u, (u, v) ∈ C) ∧
    (∀ v ∈ edgeVertices C, ∃! w, (v, w) ∈ C) ∧
    (∀ u v w : Circle, (u, v) ∈ C → (v, w) ∈ C → Circle.IsStrictCyclicTriple u v w)

/-- Constructs the `CyclicPolygon` determined by a cycle edge set `C` satisfying
`IsCycleEdges C`. -/
noncomputable def cycleOfEdges (C : Finset (Circle × Circle)) (hC : IsCycleEdges C) :
    CyclicPolygon where
  vertices := edgeVertices C
  edges := C
  nonempty := by
    obtain ⟨e, he⟩ := hC.1
    exact ⟨e.1, mem_edgeVertices_iff.mpr ⟨e.2, he⟩⟩
  edges_subset := fun ⟨u, v⟩ huv ↦
    ⟨mem_edgeVertices_iff.mpr ⟨v, huv⟩, hC.2.1 (u, v) huv⟩
  indeg_eq_one := hC.2.2.1
  outdeg_eq_one := hC.2.2.2.1
  anticlockwise := hC.2.2.2.2

@[simp] lemma cycleOfEdges_vertices (C : Finset (Circle × Circle)) (hC : IsCycleEdges C) :
    (cycleOfEdges C hC).vertices = edgeVertices C := rfl

@[simp] lemma cycleOfEdges_edges (C : Finset (Circle × Circle)) (hC : IsCycleEdges C) :
    (cycleOfEdges C hC).edges = C := rfl

lemma cycleOfEdges_self (S : CyclicPolygon) :
    ∃ hS : IsCycleEdges S.edges, cycleOfEdges S.edges hS = S := by
  have hS : IsCycleEdges S.edges := by
    refine ⟨?_, ?_, ?_, ?_, S.anticlockwise⟩
    · obtain ⟨v, hv⟩ := S.nonempty
      exact ⟨(v, S.next v), S.next_edge_mem hv⟩
    · intro ⟨u, v⟩ huv
      rw [edgeVertices_edges_eq]
      exact (S.edges_subset _ huv).2
    · intro v hv
      rw [edgeVertices_edges_eq] at hv
      exact S.indeg_eq_one v hv
    · intro v hv
      rw [edgeVertices_edges_eq] at hv
      exact S.outdeg_eq_one v hv
  refine ⟨hS, ?_⟩
  ext1
  · exact edgeVertices_edges_eq S
  · rfl

/-- The union of directed edges across a finite family of cyclic polygons. -/
noncomputable def familyEdges (F : Finset CyclicPolygon) : Finset (Circle × Circle) := by
  classical
  exact F.biUnion CyclicPolygon.edges

@[simp, grind =]
lemma mem_familyEdges_iff {F : Finset CyclicPolygon} {e : Circle × Circle} :
    e ∈ familyEdges F ↔ ∃ S ∈ F, e ∈ S.edges := by
  classical
  change e ∈ F.biUnion CyclicPolygon.edges ↔ _
  exact Finset.mem_biUnion

lemma card_familyEdges_eq_sum {F : Finset CyclicPolygon}
    (hdisj : Set.Pairwise (F : Set CyclicPolygon) (fun S₁ S₂ ↦ Disjoint S₁.edges S₂.edges)) :
    (familyEdges F).card = ∑ S ∈ F, S.edges.card := by
  classical
  change (F.biUnion CyclicPolygon.edges).card = _
  exact Finset.card_biUnion hdisj

lemma sum_familyEdges {F : Finset CyclicPolygon} {α : Type*} [AddCommMonoid α]
    (hdisj : Set.Pairwise (F : Set CyclicPolygon) (fun S₁ S₂ ↦ Disjoint S₁.edges S₂.edges))
    (g : Circle × Circle → α) :
    ∑ e ∈ familyEdges F, g e = ∑ S ∈ F, ∑ e ∈ S.edges, g e := by
  classical
  change ∑ e ∈ F.biUnion CyclicPolygon.edges, g e = _
  exact Finset.sum_biUnion hdisj

/-- Replacing a diagonal `e` by `f` in a finite set of diagonals `D`. -/
noncomputable def flipDiags (D : Finset (Sym2 Circle)) (e f : Sym2 Circle) :
    Finset (Sym2 Circle) := by
  classical
  exact insert f (D.erase e)

@[simp, grind =]
lemma mem_flipDiags_iff {D : Finset (Sym2 Circle)} {e f x : Sym2 Circle} :
    x ∈ flipDiags D e f ↔ x = f ∨ (x ∈ D ∧ x ≠ e) := by
  classical
  change x ∈ insert f (D.erase e) ↔ _
  simp [Finset.mem_insert, Finset.mem_erase, and_comm]

lemma card_flipDiags {D : Finset (Sym2 Circle)} {e f : Sym2 Circle}
    (he : e ∈ D) (hf : f ∉ D) : (flipDiags D e f).card = D.card := by
  classical
  change (insert f (D.erase e)).card = D.card
  have hne : f ∉ D.erase e := fun h ↦ hf (Finset.erase_subset _ _ h)
  rw [Finset.card_insert_of_notMem hne, Finset.card_erase_of_mem he]
  have hpos : 0 < D.card := Finset.card_pos.mpr ⟨e, he⟩
  omega

lemma flipDiags_symm {D : Finset (Sym2 Circle)} {e f : Sym2 Circle}
    (he : e ∈ D) (hf : f ∉ D) : flipDiags (flipDiags D e f) f e = D := by
  ext x
  simp only [mem_flipDiags_iff]
  constructor
  · rintro (rfl | ⟨(rfl | ⟨hxD, _⟩), hxf⟩)
    · exact he
    · exact (hxf rfl).elim
    · exact hxD
  · intro hxD
    by_cases hxe : x = e
    · exact Or.inl hxe
    · right
      refine ⟨Or.inr ⟨hxD, hxe⟩, ?_⟩
      intro hxf
      exact hf (hxf ▸ hxD)

/-- A set of diagonals `D` yields a *star decomposition* of `P` if `D ⊆ P.linkablePairs` and every
`fNext`-orbit in `P.allEdges D` is a star polygon. -/
def IsStarDecomp (P : CyclicPolygon) (D : Finset (Sym2 Circle)) : Prop :=
  D ⊆ P.linkablePairs ∧
    ∀ e ∈ P.allEdges D, ∃ hC : IsCycleEdges (P.orbit D e),
      (cycleOfEdges (P.orbit D e) hC).IsStar

/-- The finite set of star polygons in the cycle decomposition of `P(V, E, D)`. -/
noncomputable def starDecompStars (P : CyclicPolygon) (D : Finset (Sym2 Circle)) :
    Finset CyclicPolygon := by
  classical
  exact ((P.allEdges D).image (P.orbit D)).biUnion fun C ↦
    if h : IsCycleEdges C then {cycleOfEdges C h} else ∅

lemma mem_starDecompStars_iff {P : CyclicPolygon} {D : Finset (Sym2 Circle)} {S : CyclicPolygon} :
    S ∈ P.starDecompStars D ↔
      ∃ e ∈ P.allEdges D, ∃ h : IsCycleEdges (P.orbit D e),
        S = cycleOfEdges (P.orbit D e) h := by
  classical
  change S ∈ (((P.allEdges D).image (P.orbit D)).biUnion fun C ↦
    if h : IsCycleEdges C then {cycleOfEdges C h} else ∅) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨e, he, rfl⟩, hS⟩
    split_ifs at hS with h
    · exact ⟨e, he, h, Finset.mem_singleton.mp hS⟩
    · simp at hS
  · rintro ⟨e, he, h, rfl⟩
    refine ⟨P.orbit D e, ⟨e, he, rfl⟩, ?_⟩
    split_ifs
    exact Finset.mem_singleton_self _

lemma IsStarDecomp.star_of_mem {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D) : S.IsStar := by
  obtain ⟨e, he, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
  obtain ⟨hC', hstar⟩ := hD.2 e he
  exact hstar

lemma IsStarDecomp.biUnion_edges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) :
    familyEdges (P.starDecompStars D) = P.allEdges D := by
  ext e
  rw [mem_familyEdges_iff]
  constructor
  · rintro ⟨S, hS, heS⟩
    obtain ⟨e₀, _, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
    exact (mem_orbit_iff.mp heS).1
  · intro he
    obtain ⟨hC, _⟩ := hD.2 e he
    refine ⟨cycleOfEdges (P.orbit D e) hC,
      mem_starDecompStars_iff.mpr ⟨e, he, hC, rfl⟩, mem_orbit_self he⟩

lemma IsStarDecomp.pairwiseDisjoint_edges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) :
    Set.Pairwise (P.starDecompStars D : Set CyclicPolygon)
      (fun S₁ S₂ ↦ Disjoint S₁.edges S₂.edges) := by
  intro S₁ hS₁ S₂ hS₂ hne
  obtain ⟨e₁, he₁, hC₁, rfl⟩ := mem_starDecompStars_iff.mp hS₁
  obtain ⟨e₂, he₂, hC₂, rfl⟩ := mem_starDecompStars_iff.mp hS₂
  rcases orbit_disjoint_or_eq hD.1 he₁ he₂ with heq | hdisj
  · exfalso
    apply hne
    ext1
    · simp only [cycleOfEdges_vertices, heq]
    · exact heq
  · exact hdisj

/-- A star decomposition `D` of `P` is *maximal* if no proper superset of `D` yields a star
decomposition of `P`. -/
def IsMaximalStarDecomp (P : CyclicPolygon) (D : Finset (Sym2 Circle)) : Prop :=
  P.IsStarDecomp D ∧ ∀ D' : Finset (Sym2 Circle), D ⊂ D' → ¬ P.IsStarDecomp D'

/-- A *diagonal flip* from `D` to `D'` replaces one diagonal `e ∈ D` with a new diagonal `f ∉ D`. -/
def IsDiagFlip (P : CyclicPolygon) (D D' : Finset (Sym2 Circle)) : Prop :=
  P.IsStarDecomp D ∧ P.IsStarDecomp D' ∧
    ∃ e ∈ D, ∃ f ∉ D, D' = flipDiags D e f

/-- A *maximal diagonal flip* transforms a maximal star decomposition `D` to a maximal star
decomposition `D'` by replacing one diagonal `e ∈ D` with `f ∉ D`. -/
def IsMaximalDiagFlip (P : CyclicPolygon) (D D' : Finset (Sym2 Circle)) : Prop :=
  P.IsMaximalStarDecomp D ∧ P.IsMaximalStarDecomp D' ∧
    ∃ e ∈ D, ∃ f ∉ D, D' = flipDiags D e f

lemma IsMaximalDiagFlip.symm {P : CyclicPolygon} {D D' : Finset (Sym2 Circle)}
    (h : P.IsMaximalDiagFlip D D') : P.IsMaximalDiagFlip D' D := by
  obtain ⟨hD, hD', e, heD, f, hfD, rfl⟩ := h
  refine ⟨hD', hD, f, mem_flipDiags_iff.mpr (Or.inl rfl), e, ?_, (flipDiags_symm heD hfD).symm⟩
  intro he_in
  rcases mem_flipDiags_iff.mp he_in with rfl | ⟨_, hne⟩
  · exact hfD heD
  · exact hne rfl

/-- Reachability of maximal star decompositions via a finite sequence of diagonal flips. -/
def DiagFlipReachable (P : CyclicPolygon) :
    Finset (Sym2 Circle) → Finset (Sym2 Circle) → Prop :=
  Relation.ReflTransGen P.IsMaximalDiagFlip

lemma DiagFlipReachable.symm {P : CyclicPolygon} {D₁ D₂ : Finset (Sym2 Circle)}
    (h : P.DiagFlipReachable D₁ D₂) : P.DiagFlipReachable D₂ D₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head hstep.symm ih

lemma DiagFlipReachable.trans {P : CyclicPolygon} {D₁ D₂ D₃ : Finset (Sym2 Circle)}
    (h₁ : P.DiagFlipReachable D₁ D₂) (h₂ : P.DiagFlipReachable D₂ D₃) :
    P.DiagFlipReachable D₁ D₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Two angles `∠ x₁ y₁ z₁` and `∠ x₂ y₂ z₂` are *overlapped* if `y₁ = y₂` and their half-open
circle arcs `⸨z₁ x₁⟧` and `⸨z₂ x₂⟧` intersect. -/
def AreOverlapped (x₁ y₁ z₁ x₂ y₂ z₂ : Circle) : Prop :=
  y₁ = y₂ ∧ ∃ t : Circle,
    (t = x₁ ∨ Circle.IsStrictCyclicTriple z₁ t x₁) ∧
    (t = x₂ ∨ Circle.IsStrictCyclicTriple z₂ t x₂)

/-- Definitional equation for `CyclicPolygon.AreOverlapped`. -/
lemma areOverlapped_def (x₁ y₁ z₁ x₂ y₂ z₂ : Circle) :
    AreOverlapped x₁ y₁ z₁ x₂ y₂ z₂ = (y₁ = y₂ ∧ ∃ t : Circle,
      (t = x₁ ∨ Circle.IsStrictCyclicTriple z₁ t x₁) ∧
      (t = x₂ ∨ Circle.IsStrictCyclicTriple z₂ t x₂)) := rfl

lemma areOverlapped_symm {x₁ y₁ z₁ x₂ y₂ z₂ : Circle} :
    AreOverlapped x₁ y₁ z₁ x₂ y₂ z₂ ↔ AreOverlapped x₂ y₂ z₂ x₁ y₁ z₁ := by
  simp only [areOverlapped_def, eq_comm]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_comm

lemma areOverlapped_iff_endpoints {x₁ y₁ z₁ x₂ y₂ z₂ : Circle} :
    AreOverlapped x₁ y₁ z₁ x₂ y₂ z₂ ↔
      y₁ = y₂ ∧
        (x₁ = x₂ ∨ Circle.IsStrictCyclicTriple z₂ x₁ x₂ ∨
          Circle.IsStrictCyclicTriple z₁ x₂ x₁) := by
  simp only [areOverlapped_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨t, ht1, ht2⟩
    rcases ht1 with rfl | ht1 <;> rcases ht2 with rfl | ht2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ht2)
    · exact Or.inr (Or.inr ht1)
    · rcases eq_or_ne x₁ x₂ with rfl | hx₁₂
      · exact Or.inl rfl
      · rcases eq_or_ne t x₁ with rfl | htx₁
        · exact Or.inr (Or.inl ht2)
        · rcases eq_or_ne t x₂ with rfl | htx₂
          · exact Or.inr (Or.inr ht1)
          · rcases Circle.isStrictCyclicTriple_or_swap_of_ne htx₁ hx₁₂ htx₂.symm with
              htx12 | htx21
            · exact Or.inr (Or.inl (ht2.rotate.rotate.trans htx12.rotate.rotate).rotate)
            · exact Or.inr (Or.inr (ht1.rotate.rotate.trans htx21.rotate.rotate).rotate)
  · rintro (rfl | h | h)
    · exact ⟨x₁, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨x₁, Or.inl rfl, Or.inr h⟩
    · exact ⟨x₂, Or.inr h, Or.inl rfl⟩

/-- A finite family `F` of cyclic polygons is *independent* if no two distinct polygons in `F`
have overlapped angles at any shared vertex. -/
def AreIndependent (F : Finset CyclicPolygon) : Prop :=
  ∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ →
    ∀ v ∈ S₁.vertices, v ∈ S₂.vertices →
      ¬ AreOverlapped (S₁.prev v) v (S₁.next v) (S₂.prev v) v (S₂.next v)

/-- The star family induced by a star decomposition `D` is mutually angle-independent. -/
theorem IsStarDecomp.areIndependent {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) : AreIndependent (P.starDecompStars D) := by
  intro S₁ hS₁ S₂ hS₂ hne v hv₁ hv₂ ⟨_, t, ht₁, ht₂⟩
  have hvP : v ∈ P.vertices := by
    have he1 : (S₁.prev v, v) ∈ P.allEdges D := by
      rw [← hD.biUnion_edges, mem_familyEdges_iff]
      exact ⟨S₁, hS₁, S₁.prev_edge_mem hv₁⟩
    exact (mem_vertices_of_mem_allEdges hD.1 he1).2
  have hin1 : (S₁.prev v, v) ∈ S₁.edges := S₁.prev_edge_mem hv₁
  have hin2 : (S₂.prev v, v) ∈ S₂.edges := S₂.prev_edge_mem hv₂
  obtain ⟨e₁, he₁, hC₁, rfl⟩ := mem_starDecompStars_iff.mp hS₁
  obtain ⟨e₂, he₂, hC₂, rfl⟩ := mem_starDecompStars_iff.mp hS₂
  have horb_ne : P.orbit D e₁ ≠ P.orbit D e₂ := by
    intro heq
    apply hne
    ext1
    · simp only [cycleOfEdges_vertices, heq]
    · exact heq
  have hdisj : Disjoint (P.orbit D e₁) (P.orbit D e₂) :=
    (orbit_disjoint_or_eq hD.1 he₁ he₂).resolve_left horb_ne
  set S₁' := cycleOfEdges (P.orbit D e₁) hC₁
  set S₂' := cycleOfEdges (P.orbit D e₂) hC₂
  have hf_eq : ∀ {e₀ : Circle × Circle} {hC : IsCycleEdges (P.orbit D e₀)}
      (hv' : v ∈ (cycleOfEdges (P.orbit D e₀) hC).vertices),
      P.fNext D ((cycleOfEdges (P.orbit D e₀) hC).prev v, v) =
        (v, (cycleOfEdges (P.orbit D e₀) hC).next v) := by
    intro e₀ hC hv'
    set Sc := cycleOfEdges (P.orbit D e₀) hC
    have hfn := fNext_mem_orbit hD.1 (Sc.prev_edge_mem hv')
    have hfn_all := fNext_spec hD.1 (mem_orbit_iff.mp (Sc.prev_edge_mem hv')).1
    have hpair : P.fNext D (Sc.prev v, v) = (v, (P.fNext D (Sc.prev v, v)).2) :=
      Prod.ext hfn_all.1 rfl
    have hfn_in : (v, (P.fNext D (Sc.prev v, v)).2) ∈ Sc.edges := hpair ▸ hfn
    rw [hpair]
    exact congrArg (v, ·) ((Sc.outdeg_eq_one v hv').unique hfn_in (Sc.next_edge_mem hv'))
  have hin1_all : (S₁'.prev v, v) ∈ P.allEdges D := (mem_orbit_iff.mp hin1).1
  have hin2_all : (S₂'.prev v, v) ∈ P.allEdges D := (mem_orbit_iff.mp hin2).1
  have hspec1 := (fNext_eq_iff hD.1 hin1_all).mp (hf_eq hv₁)
  have hspec2 := (fNext_eq_iff hD.1 hin2_all).mp (hf_eq hv₂)
  have hne_prev : S₁'.prev v ≠ S₂'.prev v := by
    intro h
    have hin_eq : (S₁'.prev v, v) = (S₂'.prev v, v) := Prod.ext h rfl
    exact (Finset.disjoint_left.mp hdisj) hin1 (hin_eq ▸ hin2)
  have hov : AreOverlapped (S₁'.prev v) v (S₁'.next v) (S₂'.prev v) v (S₂'.next v) :=
    ⟨rfl, t, ht₁, ht₂⟩
  rw [areOverlapped_iff_endpoints] at hov
  rcases hov.2 with heq | htr1 | htr2
  · exact hne_prev heq
  · have hdiag1 : s(v, S₁'.prev v) ∈ D := by
      rcases mem_allEdges_iff.mp hin1_all with h | h
      · have hu2 := inNeighbor_angle_mem_Ioc hD.1 hvP hin2_all
        have htr_w2 : Circle.angleDiff v (S₂'.next v) < Circle.angleDiff v (S₂'.prev v) :=
          (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hspec2.2.1.rotate).2
        have hmem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr_w2).mp htr1
        rw [eq_prev_of_edge_mem h] at hmem
        linarith [hu2.2, hmem.2]
      · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD.1).mp h
    exact hspec2.2.2 (S₁'.prev v) hdiag1 htr1
  · have hdiag2 : s(v, S₂'.prev v) ∈ D := by
      rcases mem_allEdges_iff.mp hin2_all with h | h
      · have hu1 := inNeighbor_angle_mem_Ioc hD.1 hvP hin1_all
        have htr_w1 : Circle.angleDiff v (S₁'.next v) < Circle.angleDiff v (S₁'.prev v) :=
          (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hspec1.2.1.rotate).2
        have hmem := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr_w1).mp htr2
        rw [eq_prev_of_edge_mem h] at hmem
        linarith [hu1.2, hmem.2]
      · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD.1).mp h
    exact hspec1.2.2 (S₂'.prev v) hdiag2 htr2

private noncomputable def prevPrevOrbit (S : CyclicPolygon) (x : Circle) : Finset Circle := by
  classical
  exact S.vertices.filter fun z ↦ ∃ m : ℕ, (fun w ↦ S.prev (S.prev w))^[m] x = z

private lemma mem_prevPrevOrbit_iff {S : CyclicPolygon} {x z : Circle} :
    z ∈ prevPrevOrbit S x ↔
      z ∈ S.vertices ∧ ∃ m : ℕ, (fun w ↦ S.prev (S.prev w))^[m] x = z := by
  classical
  change z ∈ S.vertices.filter (fun z ↦ ∃ m : ℕ, (fun w ↦ S.prev (S.prev w))^[m] x = z) ↔ _
  simp

private lemma prev_prev_orbit_eq_vertices {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {x : Circle} (hx : x ∈ S.vertices) :
    prevPrevOrbit S x = S.vertices := by
  classical
  let σ : Circle → Circle := fun z ↦ S.prev (S.prev z)
  have hσ_mem : ∀ z ∈ S.vertices, σ z ∈ S.vertices := fun z hz ↦ S.prev_mem (S.prev_mem hz)
  have hσ_empty : ∀ z ∈ S.vertices, openArc S.vertices z (σ z) = ∅ := by
    intro z hz
    have he := hS.openArc_next_prev_eq_empty (S.prev_mem hz)
    rwa [S.next_prev hz] at he
  let Oσ : Finset Circle := prevPrevOrbit S x
  have hOσ_sub : Oσ ⊆ S.vertices := fun _ hz ↦ (mem_prevPrevOrbit_iff.mp hz).1
  have hOσ_closed : ∀ z ∈ Oσ, σ z ∈ Oσ := by
    intro z hz
    obtain ⟨hzS, m, hm⟩ := mem_prevPrevOrbit_iff.mp hz
    exact mem_prevPrevOrbit_iff.mpr ⟨hσ_mem z hzS, m + 1, by rw [Function.iterate_succ_apply', hm]⟩
  by_contra hne
  have hdiff_ne : (S.vertices \ Oσ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne (Finset.Subset.antisymm hOσ_sub (Finset.sdiff_eq_empty_iff_subset.mp h0))
  obtain ⟨z, hz_diff⟩ := hdiff_ne
  obtain ⟨hzS, hzO⟩ := Finset.mem_sdiff.mp hz_diff
  have hxO : x ∈ Oσ := mem_prevPrevOrbit_iff.mpr ⟨hx, 0, rfl⟩
  let C := Oσ.filter fun w ↦ Circle.angleDiff x w < Circle.angleDiff x z
  have hxz : x ≠ z := fun h ↦ hzO (h ▸ hxO)
  have hxC : x ∈ C :=
    Finset.mem_filter.mpr ⟨hxO, by rw [Circle.angleDiff_self']; exact Circle.angleDiff_pos hxz⟩
  obtain ⟨w, hwC, hwmax⟩ := Finset.exists_max_image C (Circle.angleDiff x) ⟨x, hxC⟩
  obtain ⟨hwO, hw_lt⟩ := Finset.mem_filter.mp hwC
  have hwS : w ∈ S.vertices := hOσ_sub hwO
  have hσwO : σ w ∈ Oσ := hOσ_closed w hwO
  have hσw_ne_z : σ w ≠ z := fun h ↦ hzO (h ▸ hσwO)
  have hσw_ne_w : w ≠ σ w := by
    intro h
    have h1 := congrArg S.next h
    dsimp only [σ] at h1
    rw [S.next_prev (S.prev_mem hwS)] at h1
    exact (S.prev_ne_next hwS) h1.symm
  have hnot_lt : ¬ Circle.angleDiff x (σ w) < Circle.angleDiff x z := by
    intro hlt
    have hmem : σ w ∈ C := Finset.mem_filter.mpr ⟨hσwO, hlt⟩
    have hle := hwmax (σ w) hmem
    rcases eq_or_ne (σ w) x with hσx | hσx
    · by_cases hwx : w = x
      · subst hwx
        exact hσw_ne_w hσx.symm
      · have htr_z : Circle.IsStrictCyclicTriple w z (σ w) := by
          have h1 : Circle.IsStrictCyclicTriple x w z :=
            Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
              ⟨Circle.angleDiff_pos (Ne.symm hwx), hw_lt⟩
          simpa [hσx] using h1.rotate
        have hmem_empty : z ∈ openArc S.vertices w (σ w) := mem_openArc_iff.mpr ⟨hzS, htr_z⟩
        rw [hσ_empty w hwS] at hmem_empty
        simp at hmem_empty
    · have h1 : Circle.angleDiff x (σ w) < Circle.angleDiff x w :=
        lt_of_le_of_ne hle (Circle.angleDiff_ne_of_ne hσw_ne_w.symm)
      have htr_x : Circle.IsStrictCyclicTriple w x (σ w) :=
        (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
          ⟨Circle.angleDiff_pos hσx.symm, h1⟩).rotate.rotate
      have hmem_empty : x ∈ openArc S.vertices w (σ w) := mem_openArc_iff.mpr ⟨hx, htr_x⟩
      rw [hσ_empty w hwS] at hmem_empty
      simp at hmem_empty
  have hgt_z : Circle.angleDiff x z < Circle.angleDiff x (σ w) :=
    lt_of_le_of_ne (not_lt.mp hnot_lt) (Circle.angleDiff_ne_of_ne hσw_ne_z.symm)
  have htr_z : Circle.IsStrictCyclicTriple w z (σ w) :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hw_lt.trans hgt_z)).mpr ⟨hw_lt, hgt_z⟩
  have hmem_empty : z ∈ openArc S.vertices w (σ w) := mem_openArc_iff.mpr ⟨hzS, htr_z⟩
  rw [hσ_empty w hwS] at hmem_empty
  simp at hmem_empty

/-- Every `k`-star has a single connected cycle under `S.next`. -/
theorem IsKStar.transitive_next {S : CyclicPolygon} {k : ℕ} (hS : S.IsKStar k)
    {x y : Circle} (hx : x ∈ S.vertices) (hy : y ∈ S.vertices) :
    ∃ n : ℕ, S.next^[n] x = y := by
  let σ : Circle → Circle := fun z ↦ S.prev (S.prev z)
  have horb := prev_prev_orbit_eq_vertices hS hy
  have hx_mem : x ∈ prevPrevOrbit S y := horb.symm ▸ hx
  obtain ⟨_, m, hm⟩ := mem_prevPrevOrbit_iff.mp hx_mem
  have hcancel : ∀ (m : ℕ) (z : Circle), z ∈ S.vertices → S.next^[2 * m] (σ^[m] z) = z := by
    intro m
    induction m with
    | zero => intro z _; rfl
    | succ k ih =>
      intro z hz
      have hσ_mem : σ^[k] z ∈ S.vertices := by
        clear ih hm
        induction k with
        | zero => exact hz
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          exact S.prev_mem (S.prev_mem iht)
      rw [Function.iterate_succ_apply', show 2 * (k + 1) = 2 * k + 2 by ring,
        Function.iterate_add_apply]
      have h2 : S.next^[2] (σ (σ^[k] z)) = σ^[k] z := by
        dsimp only [σ]
        rw [Function.iterate_succ_apply', Function.iterate_one,
          S.next_prev (S.prev_mem hσ_mem), S.next_prev hσ_mem]
      rw [h2, ih z hz]
  refine ⟨2 * m, ?_⟩
  rw [← hm]
  exact hcancel m y hy

private lemma next_iterate_mem (S : CyclicPolygon) {v : Circle} (hv : v ∈ S.vertices) (m : ℕ) :
    S.next^[m] v ∈ S.vertices := by
  induction m with
  | zero => exact hv
  | succ t iht =>
    rw [Function.iterate_succ_apply']
    exact S.next_mem iht

private lemma orbit_eq_of_partition {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD_sub : D ⊆ P.linkablePairs) {F : Finset CyclicPolygon}
    (hF_star : ∀ S ∈ F, S.IsStar)
    (hF_bi : familyEdges F = P.allEdges D)
    (hF_indep : AreIndependent F)
    {S : CyclicPolygon} (hS : S ∈ F) {e : Circle × Circle} (he : e ∈ S.edges) :
    P.orbit D e = S.edges := by
  have hfNext_star : ∀ {u v : Circle}, (u, v) ∈ S.edges → P.fNext D (u, v) = (v, S.next v) := by
    intro u v huv
    have hv : v ∈ S.vertices := (S.edges_subset _ huv).2
    have hvw : (v, S.next v) ∈ P.allEdges D :=
      hF_bi ▸ mem_familyEdges_iff.mpr ⟨S, hS, S.next_edge_mem hv⟩
    have huv_all : (u, v) ∈ P.allEdges D :=
      hF_bi ▸ mem_familyEdges_iff.mpr ⟨S, hS, huv⟩
    have htr : Circle.IsStrictCyclicTriple u v (S.next v) :=
      S.anticlockwise _ _ _ huv (S.next_edge_mem hv)
    refine (fNext_eq_iff hD_sub huv_all).mpr ⟨hvw, htr, ?_⟩
    intro x hxD hx_tr
    have hxv_all : (x, v) ∈ P.allEdges D :=
      mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD_sub).mpr (by
        rw [Sym2.eq_swap]; exact hxD)))
    obtain ⟨S', hS', hxv_S'⟩ := mem_familyEdges_iff.mp (hF_bi.symm ▸ hxv_all)
    have hv' : v ∈ S'.vertices := (S'.edges_subset _ hxv_S').2
    have hne_SS' : S ≠ S' := by
      rintro rfl
      have hux : x = u := (S.indeg_eq_one v hv).unique hxv_S' huv
      exact hx_tr.ne_two_three hux
    have hp1 : S.prev v = u := (eq_prev_of_edge_mem huv).symm
    have hp2 : x = S'.prev v := eq_prev_of_edge_mem hxv_S'
    exact hF_indep S hS S' hS' hne_SS' v hv hv'
      ⟨rfl, x, Or.inr (hp1 ▸ hx_tr), Or.inl hp2⟩
  ext e'
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨h_all, n, rfl⟩
    clear h_all
    induction n with
    | zero => exact he
    | succ m ih =>
      have hfst : ((P.fNext D)^[m] e).1 ∈ S.vertices ∧ ((P.fNext D)^[m] e).2 ∈ S.vertices :=
        S.edges_subset _ ih
      rw [Function.iterate_succ_apply', hfNext_star ih]
      exact S.next_edge_mem hfst.2
  · intro he'
    have he'_all : e' ∈ P.allEdges D := hF_bi ▸ mem_familyEdges_iff.mpr ⟨S, hS, he'⟩
    refine ⟨he'_all, ?_⟩
    obtain ⟨k, hk⟩ := hF_star S hS
    have he1 : e.1 ∈ S.vertices := (S.edges_subset _ he).1
    have he'1 : e'.1 ∈ S.vertices := (S.edges_subset _ he').1
    obtain ⟨n, hn⟩ := hk.transitive_next he1 he'1
    refine ⟨n, ?_⟩
    have hstep : ∀ m : ℕ, (P.fNext D)^[m] e = (S.next^[m] e.1, S.next^[m + 1] e.1) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact Prod.ext rfl (eq_next_of_edge_mem he)
      | succ m ihm =>
        have hmem_m : (S.next^[m] e.1, S.next^[m + 1] e.1) ∈ S.edges := by
          rw [Function.iterate_succ_apply']
          exact S.next_edge_mem (next_iterate_mem S he1 m)
        rw [Function.iterate_succ_apply', ihm, hfNext_star hmem_m,
          Function.iterate_succ_apply' S.next (m + 1)]
    rw [hstep n, Function.iterate_succ_apply', hn]
    exact Prod.ext rfl (eq_next_of_edge_mem he').symm

/-- Structural characterization: `D` yields a star decomposition of `P` if and only if
`D ⊆ P.linkablePairs` and `P.allEdges D` partitions into an independent family `F` of stars
(in which case `P.starDecompStars D = F`). -/
theorem isStarDecomp_iff_exists_independent_partition {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} :
    P.IsStarDecomp D ↔
      D ⊆ P.linkablePairs ∧ ∃ F : Finset CyclicPolygon,
        (∀ S ∈ F, S.IsStar) ∧
        familyEdges F = P.allEdges D ∧
        AreIndependent F := by
  constructor
  · intro hD
    exact ⟨hD.1, P.starDecompStars D,
      fun S hS ↦ hD.star_of_mem hS, hD.biUnion_edges, hD.areIndependent⟩
  · rintro ⟨hD_sub, F, hF_star, hF_bi, hF_indep⟩
    refine ⟨hD_sub, fun e he ↦ ?_⟩
    obtain ⟨S, hS, heS⟩ := mem_familyEdges_iff.mp (hF_bi.symm ▸ he)
    obtain ⟨hCS, _⟩ := cycleOfEdges_self S
    have heq_orb : P.orbit D e = S.edges :=
      orbit_eq_of_partition hD_sub hF_star hF_bi hF_indep hS heS
    refine ⟨heq_orb ▸ hCS, ?_⟩
    have hpoly : cycleOfEdges (P.orbit D e) (heq_orb ▸ hCS) = S := by
      ext1
      · simp only [cycleOfEdges_vertices, heq_orb, edgeVertices_edges_eq]
      · exact heq_orb
    rw [hpoly]
    exact hF_star S hS

/-- An independent star partition `F` of `P.allEdges D` coincides with `P.starDecompStars D`. -/
theorem starDecompStars_eq_of_partition {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD_sub : D ⊆ P.linkablePairs) {F : Finset CyclicPolygon}
    (hF_star : ∀ S ∈ F, S.IsStar)
    (hF_bi : familyEdges F = P.allEdges D)
    (hF_indep : AreIndependent F) :
    P.starDecompStars D = F := by
  ext S
  constructor
  · intro hS
    obtain ⟨e, he, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
    obtain ⟨S', hS', heS'⟩ := mem_familyEdges_iff.mp (hF_bi.symm ▸ he)
    have horb : P.orbit D e = S'.edges :=
      orbit_eq_of_partition hD_sub hF_star hF_bi hF_indep hS' heS'
    have hpoly : cycleOfEdges (P.orbit D e) hC = S' := by
      ext1
      · simp only [cycleOfEdges_vertices, horb, edgeVertices_edges_eq]
      · exact horb
    exact hpoly ▸ hS'
  · intro hS
    obtain ⟨v, hv⟩ := S.nonempty
    have heS : (v, S.next v) ∈ S.edges := S.next_edge_mem hv
    have he_all : (v, S.next v) ∈ P.allEdges D := hF_bi ▸ mem_familyEdges_iff.mpr ⟨S, hS, heS⟩
    have horb : P.orbit D (v, S.next v) = S.edges :=
      orbit_eq_of_partition hD_sub hF_star hF_bi hF_indep hS heS
    obtain ⟨hCS, _⟩ := cycleOfEdges_self S
    have hC : IsCycleEdges (P.orbit D (v, S.next v)) := horb ▸ hCS
    have hpoly : S = cycleOfEdges (P.orbit D (v, S.next v)) hC := by
      ext1
      · simp only [cycleOfEdges_vertices, horb, edgeVertices_edges_eq]
      · exact horb.symm
    exact mem_starDecompStars_iff.mpr ⟨(v, S.next v), he_all, hC, hpoly⟩

end OrbitsAndStarDecomp

section StarCountAndRotationSum

/-- **Lemma (`la_num_stars`)**: Every star decomposition of a cyclic polygon `P` with `n` vertices
and rotation number `r` contains exactly `n - 2 * r` stars. -/
theorem la_num_stars {P : CyclicPolygon} {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) :
    (P.starDecompStars D).card = P.vertices.card - 2 * P.rotationNumber := by
  let g : Circle × Circle → ℝ := fun e ↦
    (Circle.angleDiff e.2 e.1 - Circle.angleDiff e.2 (P.fNext D e).2) / 2
  have hstar_sum : ∀ S ∈ P.starDecompStars D,
      ∑ e ∈ S.edges, g e = Real.pi := by
    intro S hS
    obtain ⟨k, hk⟩ := hD.star_of_mem hS
    have hint := hk.sum_interiorAngle_eq_pi
    have hf_edge : ∀ v ∈ S.vertices, P.fNext D (S.prev v, v) = (v, S.next v) := by
      intro v hv
      obtain ⟨e₀, he₀, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
      set Sc := cycleOfEdges (P.orbit D e₀) hC
      have hfn := fNext_mem_orbit hD.1 (Sc.prev_edge_mem hv)
      have hfn_all := fNext_spec hD.1 (mem_orbit_iff.mp (Sc.prev_edge_mem hv)).1
      have hpair : P.fNext D (Sc.prev v, v) = (v, (P.fNext D (Sc.prev v, v)).2) :=
        Prod.ext hfn_all.1 rfl
      have hfn_in : (v, (P.fNext D (Sc.prev v, v)).2) ∈ Sc.edges := hpair ▸ hfn
      rw [hpair]
      exact congrArg (v, ·) ((Sc.outdeg_eq_one v hv).unique hfn_in (Sc.next_edge_mem hv))
    have hbij : ∑ e ∈ S.edges, g e = ∑ v ∈ S.vertices, S.interiorAngle v := by
      refine Finset.sum_nbij' (fun e ↦ e.2) (fun v ↦ (S.prev v, v)) ?_ ?_ ?_ ?_ ?_
      · exact fun e he ↦ (S.edges_subset _ he).2
      · exact fun v hv ↦ S.prev_edge_mem hv
      · exact fun e he ↦ Prod.ext (eq_prev_of_edge_mem he).symm rfl
      · exact fun _ _ ↦ rfl
      · intro e he
        have hv : e.2 ∈ S.vertices := (S.edges_subset _ he).2
        have hep : e = (S.prev e.2, e.2) := Prod.ext (eq_prev_of_edge_mem he) rfl
        have htr := S.prev_vertex_next_isStrictCyclicTriple hv
        have hlt : Circle.angleDiff e.2 (S.next e.2) < Circle.angleDiff e.2 (S.prev e.2) :=
          (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
        rw [S.interiorAngle_eq_angleDiff_div_two hv, Circle.angleDiff_eq_sub_of_le hlt.le]
        dsimp only [g]
        rw [hep, hf_edge e.2 hv]
    rw [hbij, hint]
  have hleft : ∑ S ∈ P.starDecompStars D, ∑ e ∈ S.edges, g e =
      ((P.starDecompStars D).card : ℝ) * Real.pi := by
    rw [Finset.sum_congr rfl hstar_sum, Finset.sum_const, nsmul_eq_mul]
  have hsum_bi : ∑ S ∈ P.starDecompStars D, ∑ e ∈ S.edges, g e = ∑ e ∈ P.allEdges D, g e := by
    rw [← sum_familyEdges hD.pairwiseDisjoint_edges, hD.biUnion_edges]
  have hright_all : ∑ e ∈ P.allEdges D, g e =
      (∑ e ∈ P.allEdges D, Circle.angleDiff e.2 e.1 -
        ∑ e ∈ P.allEdges D, Circle.angleDiff e.1 e.2) / 2 := by
    have hsplit : ∑ e ∈ P.allEdges D, g e =
        (∑ e ∈ P.allEdges D, Circle.angleDiff e.2 e.1 -
          ∑ e ∈ P.allEdges D, Circle.angleDiff e.2 (P.fNext D e).2) / 2 := by
      simp only [g, ← Finset.sum_div, Finset.sum_sub_distrib]
    have hbij_f : ∑ e ∈ P.allEdges D, Circle.angleDiff e.2 (P.fNext D e).2 =
        ∑ e ∈ P.allEdges D, Circle.angleDiff e.1 e.2 := by
      refine Finset.sum_bij (fun e _ ↦ P.fNext D e) ?_ ?_ ?_ ?_
      · exact fun e he ↦ (fNext_bijOn hD.1).mapsTo he
      · exact fun e₁ he₁ e₂ he₂ heq ↦ (fNext_bijOn hD.1).injOn he₁ he₂ heq
      · intro e he
        obtain ⟨e', he', heq⟩ := (fNext_bijOn hD.1).surjOn he
        exact ⟨e', he', heq⟩
      · intro e he
        rw [(fNext_spec hD.1 he).1]
    rw [hsplit, hbij_f]
  have hdiag_cancel : ∑ e ∈ directedDiags D, Circle.angleDiff e.2 e.1 =
      ∑ e ∈ directedDiags D, Circle.angleDiff e.1 e.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · exact fun ⟨u, v⟩ h ↦ mem_directedDiags_symm h
    · exact fun ⟨u, v⟩ h ↦ mem_directedDiags_symm h
    · exact fun ⟨_, _⟩ _ ↦ rfl
    · exact fun ⟨_, _⟩ _ ↦ rfl
    · exact fun ⟨_, _⟩ _ ↦ rfl
  have hedge_sum : (∑ e ∈ P.allEdges D, Circle.angleDiff e.2 e.1 -
      ∑ e ∈ P.allEdges D, Circle.angleDiff e.1 e.2) / 2 =
      ∑ v ∈ P.vertices, P.interiorAngle v := by
    rw [sum_allEdges hD.1, sum_allEdges hD.1, hdiag_cancel]
    have hcancel_sub :
        ((∑ e ∈ P.edges, Circle.angleDiff e.2 e.1 +
            ∑ e ∈ directedDiags D, Circle.angleDiff e.1 e.2) -
          (∑ e ∈ P.edges, Circle.angleDiff e.1 e.2 +
            ∑ e ∈ directedDiags D, Circle.angleDiff e.1 e.2)) / 2 =
        (∑ e ∈ P.edges, Circle.angleDiff e.2 e.1 -
          ∑ e ∈ P.edges, Circle.angleDiff e.1 e.2) / 2 := by
      ring
    rw [hcancel_sub]
    have h1 : ∑ e ∈ P.edges, Circle.angleDiff e.2 e.1 =
        ∑ v ∈ P.vertices, Circle.angleDiff v (P.prev v) := by
      refine Finset.sum_nbij' (fun e ↦ e.2) (fun v ↦ (P.prev v, v)) ?_ ?_ ?_ ?_ ?_
      · exact fun e he ↦ (P.edges_subset _ he).2
      · exact fun v hv ↦ P.prev_edge_mem hv
      · exact fun e he ↦ Prod.ext (eq_prev_of_edge_mem he).symm rfl
      · exact fun _ _ ↦ rfl
      · exact fun e he ↦ by rw [← eq_prev_of_edge_mem he]
    have h2 : ∑ e ∈ P.edges, Circle.angleDiff e.1 e.2 =
        ∑ v ∈ P.vertices, Circle.angleDiff v (P.next v) := by
      refine Finset.sum_nbij' (fun e ↦ e.1) (fun v ↦ (v, P.next v)) ?_ ?_ ?_ ?_ ?_
      · exact fun e he ↦ (P.edges_subset _ he).1
      · exact fun v hv ↦ P.next_edge_mem hv
      · exact fun e he ↦ Prod.ext rfl (eq_next_of_edge_mem he).symm
      · exact fun _ _ ↦ rfl
      · exact fun e he ↦ by rw [← eq_next_of_edge_mem he]
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have htr := P.prev_vertex_next_isStrictCyclicTriple hv
    have hlt : Circle.angleDiff v (P.next v) < Circle.angleDiff v (P.prev v) :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
    rw [P.interiorAngle_eq_angleDiff_div_two hv, Circle.angleDiff_eq_sub_of_le hlt.le]
  have heq_real : ((P.starDecompStars D).card : ℝ) * Real.pi =
      Real.pi * ((P.vertices.card : ℝ) - 2 * P.rotationNumber) := by
    rw [← hleft, hsum_bi, hright_all, hedge_sum, P.sum_interiorAngle_eq]
  have hdiff : ((P.starDecompStars D).card : ℝ) = (P.vertices.card : ℝ) - 2 * P.rotationNumber :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hlt := P.two_mul_rotationNumber_lt_card
  have hcast : ((P.starDecompStars D).card : ℝ) =
      ((P.vertices.card - 2 * P.rotationNumber : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]
    push_cast
    exact hdiff
  exact_mod_cast hcast

/-- For any star decomposition `D` of `P`, the sum of the rotation numbers of the constituent
stars equals `|D| + r(P)`. -/
theorem sum_rotationNumber_starDecompStars {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) :
    ∑ S ∈ P.starDecompStars D, S.rotationNumber = D.card + P.rotationNumber := by
  have hverts : ∀ S ∈ P.starDecompStars D, S.vertices.card = 2 * S.rotationNumber + 1 := by
    intro S hS
    obtain ⟨k, hk⟩ := hD.star_of_mem hS
    rw [hk.rotationNumber_eq, hk.2.1]
  have hsum_v : ∑ S ∈ P.starDecompStars D, S.vertices.card =
      2 * (∑ S ∈ P.starDecompStars D, S.rotationNumber) + (P.starDecompStars D).card := by
    rw [Finset.sum_congr rfl hverts, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_e : ∑ S ∈ P.starDecompStars D, S.vertices.card = (P.allEdges D).card := by
    have he : ∀ S ∈ P.starDecompStars D, S.vertices.card = S.edges.card :=
      fun S _ ↦ S.card_edges_eq.symm
    rw [Finset.sum_congr rfl he, ← card_familyEdges_eq_sum hD.pairwiseDisjoint_edges,
      hD.biUnion_edges]
  rw [card_allEdges hD.1, P.card_edges_eq] at hsum_e
  rw [la_num_stars hD] at hsum_v
  have hlt := P.two_mul_rotationNumber_lt_card
  omega

end StarCountAndRotationSum

end CyclicPolygon

end Papers.arxiv_2601_14585
