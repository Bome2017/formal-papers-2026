module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick White, "Tuza's Ryser-conjecture
   claim for four-partite hypergraphs with matching number two", arXiv:2609.14281,
   https://arxiv.org/abs/2609.14281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.IntersectingFourPartite
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Disjointness Neighborhoods, Restricted Projections, and Bipartite Min-Max

This module formalizes the Section 2 setup and the bipartite min-max identity from Patrick White's
paper on Tuza's Ryser-conjecture claim for `4`-partite hypergraphs with matching number `2`,
together with a finite-hypergraph cover compactness lift used to pass from finite `V(H)` to
arbitrary ground types `V : Type*`.

## Main declarations

- `disjointNeighborhood`: the disjointness neighborhood `D(e)` of hyperedges disjoint from `e`,
  its relation to `Hypergraph.deleteVertices`, intersecting property when `ν(H) ≤ 2`, and the
  cover bound `τ(H) ≤ |e| + τ(D(e))`.
- `edgeBase`, `edgeLabel`, `restrictedProjGraph`: the `(V₁, V₂) | (V₃, V₄)` base-label split and
  restricted bipartite projection graph `B_S` (`B_∅ = H.twoPartProj P 0 1`), `2`-partiteness, and
  König's theorem `τ(B_S) = ν(B_S)`.
- `isVertexCover_union_of_restrictedProjGraph`,
  `vertexCoverNum_le_encard_add_restrictedProjGraph_matchingNum`,
  `restrictedProjGraph_isVertexCover_of_isVertexCover`, `exists_bipartiteMinMax_eq`,
  `bipartiteMinMax_identity`: the bipartite min-max identity
  `τ(H) = min_{S ⊆ P 2 ∪ P 3} (|S| + ν(B_S))`.
- `exists_finset_hitting_of_forall_finset_subset`,
  `vertexCoverNum_le_of_forall_finset_subhypergraph`: finite-subhypergraph compactness lift for
  vertex-cover upper bounds.

## Source correspondence

- `arXiv:2609.14281`, Section 2 (`ryser42.tex:63-78`): `D(e)`, `b(h)`, `ℓ(h)`, `B_S`.
- `lem:minmax` (`ryser42.tex:70-78`): `bipartiteMinMax_identity` and `exists_bipartiteMinMax_eq`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_14281

open Hypergraph

section DisjointNeighborhood

variable {V : Type*}

/-- The disjointness neighborhood `D(e)` of a hyperedge `e` in `H`: the spanning subhypergraph
whose hyperedges are all `f ∈ E(H)` disjoint from `e`. -/
def disjointNeighborhood (H : Hypergraph V) (e : Set V) : Hypergraph V :=
  H.spanningSub {f ∈ E(H) | Disjoint f e}

/-- Definitional unfolding of `disjointNeighborhood`. -/
lemma disjointNeighborhood_def (H : Hypergraph V) (e : Set V) :
    disjointNeighborhood H e = H.spanningSub {f ∈ E(H) | Disjoint f e} := by rfl

/-- The vertex set of `disjointNeighborhood H e` equals `V(H)`. -/
@[simp]
theorem disjointNeighborhood_vertexSet (H : Hypergraph V) (e : Set V) :
    V(disjointNeighborhood H e) = V(H) := by rfl

/-- The hyperedge set of `disjointNeighborhood H e` consists of all `f ∈ E(H)` disjoint from `e`.
-/
theorem disjointNeighborhood_edgeSet (H : Hypergraph V) (e : Set V) :
    E(disjointNeighborhood H e) = {f ∈ E(H) | Disjoint f e} := by
  rw [disjointNeighborhood_def]
  exact H.spanningSub_eq_of_subset fun _ hf ↦ hf.1

/-- Membership characterization for `E(disjointNeighborhood H e)`. -/
@[simp, grind =]
theorem mem_disjointNeighborhood_edgeSet_iff {H : Hypergraph V} {e f : Set V} :
    f ∈ E(disjointNeighborhood H e) ↔ f ∈ E(H) ∧ Disjoint f e := by
  rw [disjointNeighborhood_def, mem_spanningSub_edgeSet_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩

/-- `disjointNeighborhood H e` has the same hyperedge set as `H.deleteVertices e`. -/
theorem disjointNeighborhood_edgeSet_eq_deleteVertices (H : Hypergraph V) (e : Set V) :
    E(disjointNeighborhood H e) = E(H.deleteVertices e) := by
  ext f
  simp [mem_disjointNeighborhood_edgeSet_iff, mem_deleteVertices_edgeSet_iff]

/-- `disjointNeighborhood H e` has the same extended vertex-cover number as `H.deleteVertices e`.
-/
theorem disjointNeighborhood_vertexCoverNum_eq_deleteVertices (H : Hypergraph V) (e : Set V) :
    (disjointNeighborhood H e).vertexCoverNum = (H.deleteVertices e).vertexCoverNum := by
  have hcov : ∀ T : Set V,
      (disjointNeighborhood H e).IsVertexCover T ↔ (H.deleteVertices e).IsVertexCover T := by
    intro T
    simp only [isVertexCover_iff, disjointNeighborhood_edgeSet_eq_deleteVertices]
  simp only [vertexCoverNum_def, hcov]

/-- Passing to `disjointNeighborhood H e` preserves an explicit `r`-partition `P`. -/
theorem isPartiteWith_disjointNeighborhood {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) (e : Set V) :
    (disjointNeighborhood H e).IsPartiteWith P := by
  rw [disjointNeighborhood_def]
  exact hP.spanningSub _

/-- Passing to `disjointNeighborhood H e` preserves `r`-partiteness. -/
theorem isPartite_disjointNeighborhood {H : Hypergraph V} {r : ℕ}
    (hp : H.IsPartite r) (e : Set V) :
    (disjointNeighborhood H e).IsPartite r := by
  rw [disjointNeighborhood_def]
  exact hp.spanningSub _

/-- If `H` has nonempty hyperedges and matching number at most `2`, then `E(D(e))` is an
intersecting family for every `e ∈ E(H)`. -/
theorem disjointNeighborhood_intersecting_of_matchingNum_le_two {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hν : H.matchingNum ≤ 2) {e : Set V} (he : e ∈ E(H)) :
    E(disjointNeighborhood H e).Intersecting := by
  intro f₁ hf₁ f₂ hf₂ hdisj
  rw [mem_disjointNeighborhood_edgeSet_iff] at hf₁ hf₂
  have hfe1 : f₁ ≠ e := fun h ↦
    (hne e he).ne_empty (disjoint_self.mp (h ▸ hf₁.2))
  have hfe2 : f₂ ≠ e := fun h ↦
    (hne e he).ne_empty (disjoint_self.mp (h ▸ hf₂.2))
  have h12 : f₁ ≠ f₂ := fun h ↦
    (hne f₁ hf₁.1).ne_empty (disjoint_self.mp (h ▸ hdisj))
  have hM : H.IsMatching {e, f₁, f₂} := by
    refine ⟨?_, ?_⟩
    · simp [Set.insert_subset_iff, he, hf₁.1, hf₂.1]
    · rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hab
      · exact absurd rfl hab
      · exact hf₁.2.symm
      · exact hf₂.2.symm
      · exact hf₁.2
      · exact absurd rfl hab
      · exact hdisj
      · exact hf₂.2
      · exact hdisj.symm
      · exact absurd rfl hab
  have hcard : ({e, f₁, f₂} : Set (Set V)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hfe1.symm, hfe2.symm]), Set.encard_pair h12]
    rfl
  have h3 : (3 : ℕ∞) ≤ 2 := (hcard ▸ hM.encard_le_matchingNum).trans hν
  exact absurd h3 (by decide)

/-- If `Q` is a vertex cover of `disjointNeighborhood H e`, then `e ∪ Q` is a vertex cover of `H`.
-/
theorem isVertexCover_union_of_disjointNeighborhood {H : Hypergraph V} {e Q : Set V}
    (hQ : (disjointNeighborhood H e).IsVertexCover Q) :
    H.IsVertexCover (e ∪ Q) := by
  rw [isVertexCover_iff]
  intro f hf
  by_cases hdisj : Disjoint f e
  · obtain ⟨v, hvf, hvQ⟩ := hQ f (mem_disjointNeighborhood_edgeSet_iff.mpr ⟨hf, hdisj⟩)
    exact ⟨v, hvf, Or.inr hvQ⟩
  · obtain ⟨v, hvf, hve⟩ := Set.not_disjoint_iff.mp hdisj
    exact ⟨v, hvf, Or.inl hve⟩

/-- Vertex-cover bound via the disjointness neighborhood:
`H.vertexCoverNum ≤ e.encard + (disjointNeighborhood H e).vertexCoverNum`. -/
theorem vertexCoverNum_le_edge_add_disjointNeighborhood (H : Hypergraph V) (e : Set V) :
    H.vertexCoverNum ≤ e.encard + (disjointNeighborhood H e).vertexCoverNum := by
  rw [disjointNeighborhood_vertexCoverNum_eq_deleteVertices, add_comm]
  exact H.vertexCoverNum_le_deleteVertices_add_encard e

end DisjointNeighborhood

section BaseLabelAndRestrictedProj

variable {V : Type*}

/-- The base `b(h) = h ∩ (P 0 ∪ P 1)` of a hyperedge `h` under the `2 | 2` split
`(P 0, P 1) | (P 2, P 3)`. -/
def edgeBase (P : Fin 4 → Set V) (h : Set V) : Set V :=
  h ∩ (P 0 ∪ P 1)

/-- The label `ℓ(h) = h ∩ (P 2 ∪ P 3)` of a hyperedge `h` under the `2 | 2` split
`(P 0, P 1) | (P 2, P 3)`. -/
def edgeLabel (P : Fin 4 → Set V) (h : Set V) : Set V :=
  h ∩ (P 2 ∪ P 3)

/-- Definitional unfolding of `edgeBase`. -/
lemma edgeBase_def (P : Fin 4 → Set V) (h : Set V) :
    edgeBase P h = h ∩ (P 0 ∪ P 1) := by rfl

/-- Definitional unfolding of `edgeLabel`. -/
lemma edgeLabel_def (P : Fin 4 → Set V) (h : Set V) :
    edgeLabel P h = h ∩ (P 2 ∪ P 3) := by rfl

/-- Membership characterization for `edgeBase P h`. -/
@[simp]
theorem mem_edgeBase_iff {P : Fin 4 → Set V} {h : Set V} {v : V} :
    v ∈ edgeBase P h ↔ v ∈ h ∧ (v ∈ P 0 ∨ v ∈ P 1) := by rfl

/-- Membership characterization for `edgeLabel P h`. -/
@[simp]
theorem mem_edgeLabel_iff {P : Fin 4 → Set V} {h : Set V} {v : V} :
    v ∈ edgeLabel P h ↔ v ∈ h ∧ (v ∈ P 2 ∨ v ∈ P 3) := by rfl

/-- The base `edgeBase P h` is a subset of `h`. -/
theorem edgeBase_subset (P : Fin 4 → Set V) (h : Set V) : edgeBase P h ⊆ h :=
  Set.inter_subset_left

/-- The label `edgeLabel P h` is a subset of `h`. -/
theorem edgeLabel_subset (P : Fin 4 → Set V) (h : Set V) : edgeLabel P h ⊆ h :=
  Set.inter_subset_left

/-- The base `edgeBase P h` is contained in `P 0 ∪ P 1`. -/
theorem edgeBase_subset_parts (P : Fin 4 → Set V) (h : Set V) :
    edgeBase P h ⊆ P 0 ∪ P 1 :=
  Set.inter_subset_right

/-- The label `edgeLabel P h` is contained in `P 2 ∪ P 3`. -/
theorem edgeLabel_subset_parts (P : Fin 4 → Set V) (h : Set V) :
    edgeLabel P h ⊆ P 2 ∪ P 3 :=
  Set.inter_subset_right

private lemma disjoint_baseParts_labelParts {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) : Disjoint (P 0 ∪ P 1) (P 2 ∪ P 3) := by
  refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
  · exact Set.disjoint_union_right.mpr
      ⟨hP.part_disjoint (by decide), hP.part_disjoint (by decide)⟩
  · exact Set.disjoint_union_right.mpr
      ⟨hP.part_disjoint (by decide), hP.part_disjoint (by decide)⟩

/-- Under an explicit `4`-partition `P`, `edgeBase P h` and `edgeLabel P h` are disjoint. -/
theorem disjoint_edgeBase_edgeLabel {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (h : Set V) :
    Disjoint (edgeBase P h) (edgeLabel P h) :=
  (disjoint_baseParts_labelParts hP).mono
    (edgeBase_subset_parts P h) (edgeLabel_subset_parts P h)

/-- Under an explicit `4`-partition `P`, every hyperedge `h ∈ E(H)` decomposes as
`edgeBase P h ∪ edgeLabel P h = h`. -/
theorem edgeBase_union_edgeLabel_eq {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) {h : Set V} (hh : h ∈ E(H)) :
    edgeBase P h ∪ edgeLabel P h = h := by
  ext v
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro (hv | hv)
    · exact edgeBase_subset P h hv
    · exact edgeLabel_subset P h hv
  · have hvV : v ∈ ⋃ i, P i := hP.iUnion_eq ▸ H.mem_vertexSet_of_mem_edgeSet hh hv
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvV
    fin_cases i
    · exact Or.inl ⟨hv, Or.inl hvi⟩
    · exact Or.inl ⟨hv, Or.inr hvi⟩
    · exact Or.inr ⟨hv, Or.inl hvi⟩
    · exact Or.inr ⟨hv, Or.inr hvi⟩

/-- Distinct part indices yield distinct representative vertices in any hyperedge `h ∈ E(H)`. -/
theorem partVertex_ne_partVertex {H : Hypergraph V} {r : ℕ} {P : Fin r → Set V}
    (hP : H.IsPartiteWith P) {h : Set V} (hh : h ∈ E(H)) {i j : Fin r} (hij : i ≠ j) :
    hP.partVertex hh i ≠ hP.partVertex hh j := fun heq ↦
  Set.disjoint_left.mp (hP.part_disjoint hij)
    (hP.partVertex_mem_part hh i) (heq ▸ hP.partVertex_mem_part hh j)

/-- For `h ∈ E(H)` under an explicit `4`-partition `P`, the base `edgeBase P h` equals the pair
`{hP.partVertex hh 0, hP.partVertex hh 1}`. -/
theorem edgeBase_eq_pair {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) {h : Set V} (hh : h ∈ E(H)) :
    edgeBase P h = {hP.partVertex hh 0, hP.partVertex hh 1} := by
  ext v
  simp only [mem_edgeBase_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hvh, hv0 | hv1⟩
    · exact Or.inl (hP.partVertex_eq_of_mem hh hvh hv0).symm
    · exact Or.inr (hP.partVertex_eq_of_mem hh hvh hv1).symm
  · rintro (rfl | rfl)
    · exact ⟨hP.partVertex_mem_edge hh 0, Or.inl (hP.partVertex_mem_part hh 0)⟩
    · exact ⟨hP.partVertex_mem_edge hh 1, Or.inr (hP.partVertex_mem_part hh 1)⟩

/-- For `h ∈ E(H)` under an explicit `4`-partition `P`, the label `edgeLabel P h` equals the pair
`{hP.partVertex hh 2, hP.partVertex hh 3}`. -/
theorem edgeLabel_eq_pair {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) {h : Set V} (hh : h ∈ E(H)) :
    edgeLabel P h = {hP.partVertex hh 2, hP.partVertex hh 3} := by
  ext v
  simp only [mem_edgeLabel_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hvh, hv2 | hv3⟩
    · exact Or.inl (hP.partVertex_eq_of_mem hh hvh hv2).symm
    · exact Or.inr (hP.partVertex_eq_of_mem hh hvh hv3).symm
  · rintro (rfl | rfl)
    · exact ⟨hP.partVertex_mem_edge hh 2, Or.inl (hP.partVertex_mem_part hh 2)⟩
    · exact ⟨hP.partVertex_mem_edge hh 3, Or.inr (hP.partVertex_mem_part hh 3)⟩

/-- The restricted bipartite projection graph `B_S` on `P 0 ∪ P 1`, whose edges are bases
`edgeBase P h` of hyperedges `h ∈ E(H)` whose label `edgeLabel P h` is disjoint from `S`. -/
def restrictedProjGraph (H : Hypergraph V) (P : Fin 4 → Set V) (S : Set V) : Hypergraph V where
  vertexSet := P 0 ∪ P 1
  edgeSet := {b : Set V | ∃ h ∈ E(H), Disjoint (edgeLabel P h) S ∧ edgeBase P h = b}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨h, -, -, rfl⟩
    exact edgeBase_subset_parts P h

/-- The vertex set of `restrictedProjGraph H P S` equals `P 0 ∪ P 1`. -/
@[simp]
theorem restrictedProjGraph_vertexSet (H : Hypergraph V) (P : Fin 4 → Set V) (S : Set V) :
    V(restrictedProjGraph H P S) = P 0 ∪ P 1 := by rfl

/-- The hyperedge set of `restrictedProjGraph H P S`. -/
theorem restrictedProjGraph_edgeSet (H : Hypergraph V) (P : Fin 4 → Set V) (S : Set V) :
    E(restrictedProjGraph H P S) =
      {b : Set V | ∃ h ∈ E(H), Disjoint (edgeLabel P h) S ∧ edgeBase P h = b} := by rfl

/-- Membership characterization for `E(restrictedProjGraph H P S)`. -/
@[simp, grind =]
theorem mem_restrictedProjGraph_edgeSet_iff {H : Hypergraph V} {P : Fin 4 → Set V}
    {S b : Set V} :
    b ∈ E(restrictedProjGraph H P S) ↔
      ∃ h ∈ E(H), Disjoint (edgeLabel P h) S ∧ edgeBase P h = b := by rfl

/-- At `S = ∅`, `restrictedProjGraph H P ∅` equals `H.twoPartProj P 0 1`. -/
theorem restrictedProjGraph_empty (H : Hypergraph V) (P : Fin 4 → Set V) :
    restrictedProjGraph H P ∅ = H.twoPartProj P 0 1 := by
  ext x
  · simp [twoPartProj_vertexSet]
  · simp [mem_restrictedProjGraph_edgeSet_iff, mem_twoPartProj_edgeSet_iff, edgeBase_def]

/-- When `H` has explicit `4`-partition `P`, `restrictedProjGraph H P S` is `2`-partite with
parts `![P 0, P 1]`. -/
theorem restrictedProjGraph_isPartiteWith {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (S : Set V) :
    (restrictedProjGraph H P S).IsPartiteWith ![P 0, P 1] := by
  rw [isPartiteWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hP.part_disjoint (by decide)
    · exact hP.part_disjoint (by decide)
    · exact absurd rfl hij
  · ext x
    simp [Fin.exists_fin_two]
  · intro b hb i
    rw [mem_restrictedProjGraph_edgeSet_iff] at hb
    obtain ⟨h, hh, -, rfl⟩ := hb
    fin_cases i
    · obtain ⟨v, ⟨hvh, hv0⟩, hvuniq⟩ := hP.exists_unique_mem hh 0
      exact ⟨v, ⟨⟨hvh, Or.inl hv0⟩, by simpa using hv0⟩,
        fun w ⟨⟨hwh, _⟩, hw0⟩ ↦ hvuniq w ⟨hwh, by simpa using hw0⟩⟩
    · obtain ⟨v, ⟨hvh, hv1⟩, hvuniq⟩ := hP.exists_unique_mem hh 1
      exact ⟨v, ⟨⟨hvh, Or.inr hv1⟩, by simpa using hv1⟩,
        fun w ⟨⟨hwh, _⟩, hw1⟩ ↦ hvuniq w ⟨hwh, by simpa using hw1⟩⟩

/-- When `H` has explicit `4`-partition `P`, `restrictedProjGraph H P S` is `2`-partite. -/
theorem restrictedProjGraph_isPartite {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (S : Set V) :
    (restrictedProjGraph H P S).IsPartite 2 :=
  (restrictedProjGraph_isPartiteWith hP S).isPartite

/-- When `V(H)` is finite and `H` has explicit `4`-partition `P`, the vertex set of
`restrictedProjGraph H P S` is finite. -/
theorem restrictedProjGraph_vertexSet_finite {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (hV : V(H).Finite) (S : Set V) :
    V(restrictedProjGraph H P S).Finite := by
  rw [restrictedProjGraph_vertexSet]
  exact hV.subset (Set.union_subset (hP.part_subset_vertexSet 0) (hP.part_subset_vertexSet 1))

/-- **König's theorem on `restrictedProjGraph H P S`.** When `V(H)` is finite and `H` has explicit
`4`-partition `P`, `τ(B_S) = ν(B_S)`. -/
theorem restrictedProjGraph_vertexCoverNum_eq_matchingNum {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (hV : V(H).Finite) (S : Set V) :
    (restrictedProjGraph H P S).vertexCoverNum = (restrictedProjGraph H P S).matchingNum :=
  (restrictedProjGraph_isPartite hP S).vertexCoverNum_eq_matchingNum_of_two
    (restrictedProjGraph_vertexSet_finite hP hV S)

end BaseLabelAndRestrictedProj

section BipartiteMinMax

variable {V : Type*}

private theorem exists_isVertexCover_encard_eq_of_nonempty {H : Hypergraph V}
    (hcov : ∃ T, H.IsVertexCover T) :
    ∃ T, H.IsVertexCover T ∧ T.encard = H.vertexCoverNum := by
  obtain ⟨T₀, hT₀⟩ := hcov
  obtain ⟨T, hT, hTeq⟩ := csInf_mem
    (⟨T₀.encard, T₀, hT₀, rfl⟩ : (Set.encard '' {T : Set V | H.IsVertexCover T}).Nonempty)
  exact ⟨T, hT, hTeq⟩

/-- If `Q` is a vertex cover of `restrictedProjGraph H P S`, then `S ∪ Q` is a vertex cover of
`H`. -/
theorem isVertexCover_union_of_restrictedProjGraph {H : Hypergraph V} {P : Fin 4 → Set V}
    {S Q : Set V} (hQ : (restrictedProjGraph H P S).IsVertexCover Q) :
    H.IsVertexCover (S ∪ Q) := by
  rw [isVertexCover_iff]
  intro h hh
  by_cases hdisj : Disjoint (edgeLabel P h) S
  · have hb : edgeBase P h ∈ E(restrictedProjGraph H P S) :=
      mem_restrictedProjGraph_edgeSet_iff.mpr ⟨h, hh, hdisj, rfl⟩
    obtain ⟨v, hvb, hvQ⟩ := hQ (edgeBase P h) hb
    exact ⟨v, edgeBase_subset P h hvb, Or.inr hvQ⟩
  · obtain ⟨v, hvl, hvS⟩ := Set.not_disjoint_iff.mp hdisj
    exact ⟨v, edgeLabel_subset P h hvl, Or.inl hvS⟩

/-- Upper bound in the bipartite min-max identity: for any `S`,
`H.vertexCoverNum ≤ S.encard + (restrictedProjGraph H P S).matchingNum`. -/
theorem vertexCoverNum_le_encard_add_restrictedProjGraph_matchingNum {H : Hypergraph V}
    {P : Fin 4 → Set V} (hP : H.IsPartiteWith P) (hV : V(H).Finite) (S : Set V) :
    H.vertexCoverNum ≤ S.encard + (restrictedProjGraph H P S).matchingNum := by
  let B := restrictedProjGraph H P S
  have hBne : B.HasNonemptyEdges :=
    (restrictedProjGraph_isPartite hP S).hasNonemptyEdges (by omega)
  have hBcov : ∃ Q, B.IsVertexCover Q :=
    B.exists_isVertexCover_iff_hasNonemptyEdges.mpr hBne
  obtain ⟨Q, hQ, hQeq⟩ := exists_isVertexCover_encard_eq_of_nonempty hBcov
  have hSQ : H.IsVertexCover (S ∪ Q) := isVertexCover_union_of_restrictedProjGraph hQ
  calc
    H.vertexCoverNum ≤ (S ∪ Q).encard := hSQ.vertexCoverNum_le_encard
    _ ≤ S.encard + Q.encard := Set.encard_union_le S Q
    _ = S.encard + B.vertexCoverNum := by rw [hQeq]
    _ = S.encard + B.matchingNum := by
      rw [restrictedProjGraph_vertexCoverNum_eq_matchingNum hP hV S]

/-- If `C` is a vertex cover of `H`, then `C ∩ (P 0 ∪ P 1)` is a vertex cover of
`restrictedProjGraph H P (C ∩ (P 2 ∪ P 3))`. -/
theorem restrictedProjGraph_isVertexCover_of_isVertexCover {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) {C : Set V} (hC : H.IsVertexCover C) :
    (restrictedProjGraph H P (C ∩ (P 2 ∪ P 3))).IsVertexCover (C ∩ (P 0 ∪ P 1)) := by
  rw [isVertexCover_iff]
  intro b hb
  rw [mem_restrictedProjGraph_edgeSet_iff] at hb
  obtain ⟨h, hh, hdisj, rfl⟩ := hb
  obtain ⟨v, hvh, hvC⟩ := hC h hh
  have hv_union : v ∈ edgeBase P h ∪ edgeLabel P h :=
    (edgeBase_union_edgeLabel_eq hP hh).symm ▸ hvh
  rcases hv_union with hvb | hvl
  · exact ⟨v, hvb, hvC, edgeBase_subset_parts P h hvb⟩
  · exact absurd (Set.disjoint_left.mp hdisj hvl ⟨hvC, edgeLabel_subset_parts P h hvl⟩) False.elim

/-- Attainment of the minimum in the bipartite min-max identity: there exists `S ⊆ P 2 ∪ P 3`
with `S.encard + (restrictedProjGraph H P S).matchingNum = H.vertexCoverNum`. -/
theorem exists_bipartiteMinMax_eq {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (hV : V(H).Finite) :
    ∃ S : Set V, S ⊆ P 2 ∪ P 3 ∧
      S.encard + (restrictedProjGraph H P S).matchingNum = H.vertexCoverNum := by
  have hHne : H.HasNonemptyEdges := hP.hasNonemptyEdges (by omega)
  have hHcov : ∃ C, H.IsVertexCover C :=
    H.exists_isVertexCover_iff_hasNonemptyEdges.mpr hHne
  obtain ⟨C, hC, hCeq⟩ := exists_isVertexCover_encard_eq_of_nonempty hHcov
  let S : Set V := C ∩ (P 2 ∪ P 3)
  let Q : Set V := C ∩ (P 0 ∪ P 1)
  have hSsub : S ⊆ P 2 ∪ P 3 := Set.inter_subset_right
  have hQcov : (restrictedProjGraph H P S).IsVertexCover Q :=
    restrictedProjGraph_isVertexCover_of_isVertexCover hP hC
  have hB_le : (restrictedProjGraph H P S).matchingNum ≤ Q.encard := by
    rw [← restrictedProjGraph_vertexCoverNum_eq_matchingNum hP hV S]
    exact hQcov.vertexCoverNum_le_encard
  have hdisjSQ : Disjoint S Q :=
    (disjoint_baseParts_labelParts hP).symm.mono Set.inter_subset_right Set.inter_subset_right
  have hSQ_le : S.encard + Q.encard ≤ H.vertexCoverNum := by
    have hunion := Set.encard_union_add_encard_inter S Q
    rw [hdisjSQ.inter_eq, Set.encard_empty, add_zero] at hunion
    have hsubC : S ∪ Q ⊆ C := Set.union_subset Set.inter_subset_left Set.inter_subset_left
    exact hunion.symm.trans_le ((Set.encard_le_encard hsubC).trans_eq hCeq)
  have hle : S.encard + (restrictedProjGraph H P S).matchingNum ≤ H.vertexCoverNum :=
    (add_le_add_right hB_le S.encard).trans hSQ_le
  have hge : H.vertexCoverNum ≤ S.encard + (restrictedProjGraph H P S).matchingNum :=
    vertexCoverNum_le_encard_add_restrictedProjGraph_matchingNum hP hV S
  exact ⟨S, hSsub, le_antisymm hle hge⟩

/-- **Bipartite min-max identity.** For any `4`-partite hypergraph `H` with explicit partition `P`
and finite vertex set `V(H)`,
`H.vertexCoverNum = ⨅ S : {S : Set V // S ⊆ P 2 ∪ P 3}, S.1.encard + ν(B_S)`. -/
theorem bipartiteMinMax_identity {H : Hypergraph V} {P : Fin 4 → Set V}
    (hP : H.IsPartiteWith P) (hV : V(H).Finite) :
    H.vertexCoverNum =
      ⨅ S : {S : Set V // S ⊆ P 2 ∪ P 3},
        S.1.encard + (restrictedProjGraph H P S.1).matchingNum := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun S ↦ vertexCoverNum_le_encard_add_restrictedProjGraph_matchingNum hP hV S.1
  · obtain ⟨S, hS, heq⟩ := exists_bipartiteMinMax_eq hP hV
    exact (iInf_le (fun S : {S : Set V // S ⊆ P 2 ∪ P 3} ↦
      S.1.encard + (restrictedProjGraph H P S.1).matchingNum) ⟨S, hS⟩).trans_eq heq

end BipartiteMinMax

section CompactnessLift

/-- **Finite-hypergraph hitting-set compactness lemma.** If every set in `E : Set (Set V)` is
finite and every finite subfamily `F ⊆ E` admits a hitting `Finset V` of cardinality at most `k`,
then `E` itself admits a hitting `Finset V` of cardinality at most `k`. -/
theorem exists_finset_hitting_of_forall_finset_subset {V : Type*} (E : Set (Set V)) (k : ℕ)
    (hfin : ∀ e ∈ E, e.Finite)
    (hsub : ∀ F : Finset (Set V), ↑F ⊆ E →
      ∃ T : Finset V, T.card ≤ k ∧ ∀ e ∈ F, (e ∩ ↑T).Nonempty) :
    ∃ T : Finset V, T.card ≤ k ∧ ∀ e ∈ E, (e ∩ ↑T).Nonempty := by
  classical
  induction k generalizing E with
  | zero =>
    refine ⟨∅, by simp, fun e he ↦ ?_⟩
    obtain ⟨T, hT0, hThit⟩ := hsub {e} (by simp [he])
    have hTeq : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT0)
    obtain ⟨v, -, hvT⟩ := hThit e (Finset.mem_singleton_self e)
    rw [hTeq, Finset.coe_empty] at hvT
    exact hvT.elim
  | succ k ih =>
    by_cases hE : E = ∅
    · subst hE
      exact ⟨∅, by simp, fun _ he ↦ he.elim⟩
    · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hE
      by_cases hgood : ∃ v ∈ e₀, ∀ F : Finset (Set V), ↑F ⊆ {e ∈ E | v ∉ e} →
          ∃ T : Finset V, T.card ≤ k ∧ ∀ e ∈ F, (e ∩ ↑T).Nonempty
      · obtain ⟨v, -, hv⟩ := hgood
        obtain ⟨T, hTcard, hThit⟩ := ih {e ∈ E | v ∉ e} (fun e he ↦ hfin e he.1) hv
        refine ⟨insert v T, (Finset.card_insert_le v T).trans (Nat.add_le_add_right hTcard 1),
          fun e he ↦ ?_⟩
        by_cases hve : v ∈ e
        · exact ⟨v, hve, by simp⟩
        · obtain ⟨w, hwe, hwT⟩ := hThit e ⟨he, hve⟩
          exact ⟨w, hwe, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hwT))⟩
      · push Not at hgood
        have hbad : ∀ v : V, v ∈ e₀ →
            ∃ F : Finset (Set V), ↑F ⊆ {e ∈ E | v ∉ e} ∧
              ∀ T : Finset V, T.card ≤ k → ∃ e ∈ F, e ∩ ↑T = ∅ := fun v hv ↦ hgood v hv
        choose F hFsub hFbad using hbad
        let e₀Fin : Finset V := (hfin e₀ he₀).toFinset
        let F_all : Finset (Set V) :=
          insert e₀ (e₀Fin.biUnion fun v ↦ if hv : v ∈ e₀ then F v hv else ∅)
        have hF_all : ↑F_all ⊆ E := by
          intro e he
          simp only [F_all, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            Finset.mem_biUnion] at he
          rcases he with rfl | ⟨v, _, heFv⟩
          · exact he₀
          · split_ifs at heFv with hv
            · exact (hFsub v hv heFv).1
            · exact (Finset.notMem_empty _ heFv).elim
        obtain ⟨T, hTcard, hThit⟩ := hsub F_all hF_all
        obtain ⟨v, hve₀, hvT⟩ := hThit e₀ (Finset.mem_insert_self _ _)
        have hvT' : v ∈ T := Finset.mem_coe.mp hvT
        have hT'card : (T.erase v).card ≤ k := by
          rw [Finset.card_erase_of_mem hvT']
          omega
        obtain ⟨e, heFv, henot⟩ := hFbad v hve₀ (T.erase v) hT'card
        have he_all : e ∈ F_all := by
          apply Finset.mem_insert_of_mem
          refine Finset.mem_biUnion.mpr ⟨v, (hfin e₀ he₀).mem_toFinset.mpr hve₀, ?_⟩
          simp [hve₀, heFv]
        obtain ⟨w, hwe, hwT⟩ := hThit e he_all
        have hne : w ≠ v := fun heq ↦ (hFsub v hve₀ heFv).2 (heq ▸ hwe)
        have hw_mem : w ∈ e ∩ ↑(T.erase v) :=
          ⟨hwe, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hwT⟩)⟩
        rw [henot] at hw_mem
        exact hw_mem.elim

/-- **Finite-subhypergraph compactness lift for vertex-cover bounds.** If every finite
`r`-partite subhypergraph `H'` of an `r`-partite hypergraph `H` with
`H'.matchingNum ≤ H.matchingNum` satisfies `H'.vertexCoverNum ≤ k`, then
`H.vertexCoverNum ≤ k`. -/
theorem vertexCoverNum_le_of_forall_finset_subhypergraph {V : Type*} {H : Hypergraph V}
    {r k : ℕ} (hp : H.IsPartite r)
    (hbound : ∀ H' : Hypergraph V, V(H').Finite → H'.IsSubhypergraph H → H'.IsPartite r →
      H'.matchingNum ≤ H.matchingNum → H'.vertexCoverNum ≤ k) :
    H.vertexCoverNum ≤ k := by
  classical
  have hfin : ∀ e ∈ E(H), e.Finite := fun _ he ↦ hp.isUniform.finite_of_mem he
  have hsub : ∀ F : Finset (Set V), ↑F ⊆ E(H) →
      ∃ T : Finset V, T.card ≤ k ∧ ∀ e ∈ F, (e ∩ ↑T).Nonempty := by
    intro F hFE
    let X : Set V := ⋃₀ (F : Set (Set V))
    let H' : Hypergraph V := H.induce X
    have hXfin : X.Finite := F.finite_toSet.sUnion fun e he ↦ hfin e (hFE he)
    have hV' : V(H').Finite :=
      hXfin.subset (by rw [induce_vertexSet]; exact Set.inter_subset_right)
    have hsubH : H'.IsSubhypergraph H := H.isSubhypergraph_induce X
    have hp' : H'.IsPartite r := hp.induce X
    have hν' : H'.matchingNum ≤ H.matchingNum := hsubH.matchingNum_le
    have hτ' : H'.vertexCoverNum ≤ k := hbound H' hV' hsubH hp' hν'
    have hne_top : H'.vertexCoverNum ≠ ⊤ :=
      (lt_of_le_of_lt hτ' (ENat.natCast_lt_top k)).ne
    have hcov_ne : (Set.encard '' {T : Set V | H'.IsVertexCover T}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : H'.vertexCoverNum = ⊤ := by rw [vertexCoverNum_def, hemp, sInf_empty]
      exact hne_top htop
    obtain ⟨T₀, hT₀, hT₀eq⟩ := csInf_mem hcov_ne
    have hT₁cov : H'.IsVertexCover (T₀ ∩ V(H')) := hT₀.inter_vertexSet
    have hT₁fin : (T₀ ∩ V(H')).Finite := hV'.subset Set.inter_subset_right
    refine ⟨hT₁fin.toFinset, ?_, fun e heF ↦ ?_⟩
    · have hcard : (hT₁fin.toFinset.card : ℕ∞) ≤ (k : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hT₁fin.coe_toFinset]
        exact (Set.encard_le_encard Set.inter_subset_left).trans (hT₀eq.symm ▸ hτ')
      exact Nat.cast_le.mp hcard
    · have heH' : e ∈ E(H') :=
        mem_induce_edgeSet_iff.mpr ⟨hFE heF, Set.subset_sUnion_of_mem heF⟩
      rw [hT₁fin.coe_toFinset]
      exact hT₁cov e heH'
  obtain ⟨T, hTcard, hThit⟩ := exists_finset_hitting_of_forall_finset_subset E(H) k hfin hsub
  have hcov : H.IsVertexCover (T : Set V) := hThit
  calc
    H.vertexCoverNum ≤ (T : Set V).encard := hcov.vertexCoverNum_le_encard
    _ = (T.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ (k : ℕ∞) := Nat.cast_le.mpr hTcard

end CompactnessLift

end Papers.arxiv_2609_14281
