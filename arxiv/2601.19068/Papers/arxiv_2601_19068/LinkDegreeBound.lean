module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoliang Tang, Hehui Wu, Junchi Zhang,
   "The linear Turán number of the 3-graph $P_5$", arXiv:2601.19068 (v1),
   https://arxiv.org/abs/2601.19068. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19068.Defs

/-!
# Link-Graph Degree Bounds and Excluded Edge Degree Triple `(5, 5, 4)`

This module formalizes the link-graph degree bounds and the exclusion of `(5, 5, 4)`-edges in
`2 P_2`-free linear `3`-uniform hypergraphs for `arXiv:2601.19068v1`, proved unconditionally under
standard Lean axioms from `G.IsLinear` and `¬ (disjointCopies 2 (loosePath 3 2)).Embeds G`.

## Main declarations

- `Papers.arxiv_2601_19068.embeds_two_p2_of_disjoint_p2_sets`: vertex-disjoint induced `P_2`
  embeddings assemble into an embedding of `2 P_2` (`disjointCopies 2 (loosePath 3 2)`).
- `Papers.arxiv_2601_19068.monochromatic_pairs_intersect`: two pairs of link edges of distinct
  colors in a `2 P_2`-free linear `3`-graph must intersect.
- `Papers.arxiv_2601_19068.bicolored_cherry_intersects_monochromatic_pair`: a two-colored link
  cherry and a monochromatic link pair of a third color must intersect.
- `Papers.arxiv_2601_19068.linkEdgesOf`: the `2`-uniform link matching of a vertex outside a
  given subset `S`.
- `Papers.arxiv_2601_19068.degree_le_three_of_adj_of_six_le_degree`,
  `Papers.arxiv_2601_19068.degree_le_two_of_not_adj_of_five_le_degree`: neighbor and
  non-neighbor vertex degree bounds near high-degree vertices.
- `Papers.arxiv_2601_19068.redGreen_cycle8_and_blue_chords`: alternating `8`-cycle structure of
  two `4`-edge link matchings and chord property of a third `3`-edge link matching.
- `Papers.arxiv_2601_19068.not_hasEdgeDegreeGe_five_five_four`: no hyperedge has degree triple
  dominating `(5, 5, 4)`.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 1504–1511 (`\label{lm8}`, Lemma 4.2): `degree_le_three_of_adj_of_six_le_degree`,
    `degree_le_two_of_not_adj_of_five_le_degree`.
  - Lines 1527–1584 (`\label{H123}`, Claim 4.4): `redGreen_cycle8_and_blue_chords`.
  - Lines 1517–1524, 1729–1734 (`\label{degreelist}`, Lemma 4.3):
    `not_hasEdgeDegreeGe_five_five_four`.

## Formalization Notes

- In `arXiv:2601.19068v1`, `main.tex:1731` (proof of Lemma 4.3) writes "there are at most one
  chord of length 2" after ruling out pairs of chords of length `3`; this is a prose slip for "at
  most one chord of length 3" (as immediately used in `main.tex:1733`).
- `Hypergraph.Adj` is reflexive on non-isolated vertices (`v ∈ e ∧ v ∈ e`), so
  `degree_le_three_of_adj_of_six_le_degree` includes `u ≠ v` explicitly.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Disjoint `P_2` Link-Graph Helper Lemmas -/

section LinkHelpers

variable {V : Type*} [DecidableEq V]

private lemma range_subset_of_isEmbed_loosePath_two_induce {G : UniformHypergraph 3 V}
    {S : Finset V} {f : Fin (1 + (3 - 1) * 2) → V}
    (hf : (loosePath 3 2).IsEmbed (G.induce S) f) :
    Set.range f ⊆ (S : Set V) ∧ (loosePath 3 2).IsEmbed G f := by
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hmem : ∀ j : Fin 2, (loosePathEdge 3 2 j).image f ∈ (G.induce S).edges := fun j ↦
    (isHom_iff.mp hfhom) _ (mem_edges_loosePath_iff.mpr ⟨j, rfl⟩)
  refine ⟨?_, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦
    (mem_induce_edges_iff.mp ((isHom_iff.mp hfhom) e he)).1⟩⟩
  rintro _ ⟨w, rfl⟩
  by_cases hw : w.1 ≤ 2
  · have hw0 : w ∈ loosePathEdge 3 2 ⟨0, by decide⟩ := by
      rw [mem_loosePathEdge_iff]; exact ⟨by dsimp; omega, by dsimp; omega⟩
    exact (mem_induce_edges_iff.mp (hmem ⟨0, by decide⟩)).2 (mem_image_of_mem f hw0)
  · have hw1 : w ∈ loosePathEdge 3 2 ⟨1, by decide⟩ := by
      rw [mem_loosePathEdge_iff]; exact ⟨by dsimp; omega, by dsimp; omega⟩
    exact (mem_induce_edges_iff.mp (hmem ⟨1, by decide⟩)).2 (mem_image_of_mem f hw1)

/-- If two disjoint vertex subsets `S₁` and `S₂` each induce an embedded copy of `P_2`
(`loosePath 3 2`), then `G` contains an embedded copy of `2 P_2`
(`disjointCopies 2 (loosePath 3 2)`). -/
theorem embeds_two_p2_of_disjoint_p2_sets {G : UniformHypergraph 3 V} {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (h₁ : (loosePath 3 2).Embeds (G.induce S₁))
    (h₂ : (loosePath 3 2).Embeds (G.induce S₂)) :
    (disjointCopies 2 (loosePath 3 2)).Embeds G := by
  rcases embeds_iff.mp h₁ with ⟨f₁, hf₁⟩
  rcases embeds_iff.mp h₂ with ⟨f₂, hf₂⟩
  obtain ⟨hr₁, hemb₁⟩ := range_subset_of_isEmbed_loosePath_two_induce hf₁
  obtain ⟨hr₂, hemb₂⟩ := range_subset_of_isEmbed_loosePath_two_induce hf₂
  let emb : Fin 2 → Fin (1 + (3 - 1) * 2) ↪ V :=
    ![⟨f₁, (isEmbed_iff.mp hemb₁).1⟩, ⟨f₂, (isEmbed_iff.mp hemb₂).1⟩]
  refine embeds_disjointCopies_iff.mpr ⟨emb, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact (Finset.disjoint_coe.mpr hdisj).mono hr₁ hr₂
    · exact ((Finset.disjoint_coe.mpr hdisj).mono hr₁ hr₂).symm
    · exact (hij rfl).elim
  · fin_cases i
    · exact hemb₁
    · exact hemb₂

private lemma embeds_loosePath_two_induce_of_inter {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hne : e₁ ≠ e₂)
    (hinter : (e₁ ∩ e₂).Nonempty) :
    (loosePath 3 2).Embeds (G.induce (e₁ ∪ e₂)) := by
  rcases hinter with ⟨z, hz⟩
  rcases mem_inter.mp hz with ⟨hz₁, hz₂⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hz₁, G.edge_card e₁ he₁]) with
    ⟨x₁, y₁, hxy₁, her₁⟩
  rcases card_eq_two.mp (by rw [card_erase_of_mem hz₂, G.edge_card e₂ he₂]) with
    ⟨x₂, y₂, hxy₂, her₂⟩
  have he₁_eq : e₁ = {x₁, y₁, z} := by
    rw [← insert_erase hz₁, her₁]; ext w; simp [or_left_comm, or_comm]
  have he₂_eq : e₂ = {z, x₂, y₂} := by rw [← insert_erase hz₂, her₂]
  have hx₁z : x₁ ≠ z := by rintro rfl; exact notMem_erase x₁ e₁ (her₁ ▸ by simp)
  have hy₁z : y₁ ≠ z := by rintro rfl; exact notMem_erase y₁ e₁ (her₁ ▸ by simp)
  have hx₂z : x₂ ≠ z := by rintro rfl; exact notMem_erase x₂ e₂ (her₂ ▸ by simp)
  have hy₂z : y₂ ≠ z := by rintro rfl; exact notMem_erase y₂ e₂ (her₂ ▸ by simp)
  have hx₂_not : x₂ ∉ e₁ := fun hx₂e₁ ↦
    hne (hlin.eq_of_pair_subset he₁ he₂ hx₂z hx₂e₁ hz₁ (he₂_eq ▸ by simp) hz₂)
  have hy₂_not : y₂ ∉ e₁ := fun hy₂e₁ ↦
    hne (hlin.eq_of_pair_subset he₁ he₂ hy₂z hy₂e₁ hz₁ (he₂_eq ▸ by simp) hz₂)
  have hnodup : [x₁, y₁, z, x₂, y₂].Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, by simp [hxy₂], List.nodup_singleton y₂⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl | rfl)
      · exact hxy₁ rfl
      · exact hx₁z rfl
      · exact hx₂_not (he₁_eq ▸ by simp)
      · exact hy₂_not (he₁_eq ▸ by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl | rfl)
      · exact hy₁z rfl
      · exact hx₂_not (he₁_eq ▸ by simp)
      · exact hy₂_not (he₁_eq ▸ by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl)
      · exact hx₂z.symm rfl
      · exact hy₂z.symm rfl
  rw [← exists_isLinearPathSeq_iff_embeds_loosePath]
  let L : List V := [x₁, y₁, z, x₂, y₂]
  let w : Fin 5 → V := fun i ↦ L[i.1]
  refine ⟨w, ?_⟩
  rw [isLinearPathSeq_def]
  refine ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup) hij)),
    fun j ↦ ?_⟩
  fin_cases j
  · refine mem_induce_edges_iff.mpr ⟨by simpa [w, L, he₁_eq] using he₁, fun v hv ↦ ?_⟩
    exact mem_union_left _ (by simpa [w, L, he₁_eq] using hv)
  · refine mem_induce_edges_iff.mpr ⟨by simpa [w, L, he₂_eq] using he₂, fun v hv ↦ ?_⟩
    exact mem_union_right _ (by simpa [w, L, he₂_eq] using hv)

private lemma not_disjoint_p2_pairs {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G)
    {e₁ e₂ f₁ f₂ : Finset V} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) (hne₁ : e₁ ≠ e₂)
    (hi₁ : (e₁ ∩ e₂).Nonempty) (hf₁ : f₁ ∈ G.edges) (hf₂ : f₂ ∈ G.edges) (hne₂ : f₁ ≠ f₂)
    (hi₂ : (f₁ ∩ f₂).Nonempty) :
    ¬ Disjoint (e₁ ∪ e₂) (f₁ ∪ f₂) := fun hdisj ↦
  h2p2 (embeds_two_p2_of_disjoint_p2_sets hdisj
    (embeds_loosePath_two_induce_of_inter hlin he₁ he₂ hne₁ hi₁)
    (embeds_loosePath_two_induce_of_inter hlin hf₁ hf₂ hne₂ hi₂))

private lemma triple_ne_of_pair_ne {a₁ b₁ a₂ b₂ z : V} {S : Finset V} (hz : z ∈ S)
    (hd : Disjoint ({a₁, b₁, a₂, b₂} : Finset V) S) (hne : ({a₁, b₁} : Finset V) ≠ {a₂, b₂}) :
    ({a₁, b₁, z} : Finset V) ≠ {a₂, b₂, z} := fun h ↦ hne (by
  have ha₁ : a₁ ≠ z := by rintro rfl; exact disjoint_left.mp hd (by simp : a₁ ∈ _) hz
  have hb₁ : b₁ ≠ z := by rintro rfl; exact disjoint_left.mp hd (by simp : b₁ ∈ _) hz
  have ha₂ : a₂ ≠ z := by rintro rfl; exact disjoint_left.mp hd (by simp : a₂ ∈ _) hz
  have hb₂ : b₂ ≠ z := by rintro rfl; exact disjoint_left.mp hd (by simp : b₂ ∈ _) hz
  have her : ∀ x y : V, x ≠ z → y ≠ z → ({x, y, z} : Finset V).erase z = {x, y} := by
    intro x y hx hy; ext w; simp only [mem_erase, mem_insert, mem_singleton]; grind
  rw [← her a₁ b₁ ha₁ hb₁, ← her a₂ b₂ ha₂ hb₂, h])

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, if `{x₁, y₁} ≠ {x₂, y₂}` are link edges of
`z₁` outside `{z₁, z₂}` and `{u₁, v₁} ≠ {u₂, v₂}` are link edges of a distinct vertex `z₂` outside
`{z₁, z₂}`, then `{x₁, y₁, x₂, y₂}` and `{u₁, v₁, u₂, v₂}` intersect. -/
theorem monochromatic_pairs_intersect {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {z₁ z₂ x₁ y₁ x₂ y₂ u₁ v₁ u₂ v₂ : V}
    (hz : z₁ ≠ z₂) (hx : Disjoint ({x₁, y₁, x₂, y₂} : Finset V) {z₁, z₂})
    (hne₁ : ({x₁, y₁} : Finset V) ≠ {x₂, y₂})
    (he₁ : ({x₁, y₁, z₁} : Finset V) ∈ G.edges) (he₂ : ({x₂, y₂, z₁} : Finset V) ∈ G.edges)
    (hu : Disjoint ({u₁, v₁, u₂, v₂} : Finset V) {z₁, z₂})
    (hne₂ : ({u₁, v₁} : Finset V) ≠ {u₂, v₂})
    (hf₁ : ({u₁, v₁, z₂} : Finset V) ∈ G.edges) (hf₂ : ({u₂, v₂, z₂} : Finset V) ∈ G.edges) :
    (({x₁, y₁, x₂, y₂} : Finset V) ∩ {u₁, v₁, u₂, v₂}).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
  refine not_disjoint_p2_pairs hlin h2p2 he₁ he₂
    (triple_ne_of_pair_ne (by simp) hx hne₁) ⟨z₁, mem_inter.mpr ⟨by simp, by simp⟩⟩
    hf₁ hf₂ (triple_ne_of_pair_ne (by simp) hu hne₂) ⟨z₂, mem_inter.mpr ⟨by simp, by simp⟩⟩
    (disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
  have hw₁' : w = z₁ ∨ w ∈ ({x₁, y₁, x₂, y₂} : Finset V) := by
    simp only [mem_union, mem_insert, mem_singleton] at hw₁ ⊢; tauto
  have hw₂' : w = z₂ ∨ w ∈ ({u₁, v₁, u₂, v₂} : Finset V) := by
    simp only [mem_union, mem_insert, mem_singleton] at hw₂ ⊢; tauto
  rcases hw₁' with rfl | hw₁'' <;> rcases hw₂' with hEq | hw₂''
  · exact hz hEq
  · exact disjoint_left.mp hu hw₂'' (by simp)
  · exact disjoint_left.mp hx hw₁'' (hEq ▸ by simp)
  · exact disjoint_left.mp h_empty hw₁'' hw₂''

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, for pairwise-distinct vertices
`z₁, z₂, z₃`, if `{u₁, u₂}` has link color `z₁` and `{u₂, u₃}` has link color `z₂` outside
`{z₁, z₂, z₃}`, while `{x₁, y₁} ≠ {x₂, y₂}` both have link color `z₃` outside `{z₁, z₂, z₃}`, then
`{u₁, u₂, u₃}` and `{x₁, y₁, x₂, y₂}` intersect. -/
theorem bicolored_cherry_intersects_monochromatic_pair {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G)
    {z₁ z₂ z₃ u₁ u₂ u₃ x₁ y₁ x₂ y₂ : V}
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    (hu : Disjoint ({u₁, u₂, u₃} : Finset V) {z₁, z₂, z₃})
    (he₁ : ({u₁, u₂, z₁} : Finset V) ∈ G.edges) (he₂ : ({u₂, u₃, z₂} : Finset V) ∈ G.edges)
    (hx : Disjoint ({x₁, y₁, x₂, y₂} : Finset V) {z₁, z₂, z₃})
    (hne : ({x₁, y₁} : Finset V) ≠ {x₂, y₂})
    (hf₁ : ({x₁, y₁, z₃} : Finset V) ∈ G.edges) (hf₂ : ({x₂, y₂, z₃} : Finset V) ∈ G.edges) :
    (({u₁, u₂, u₃} : Finset V) ∩ {x₁, y₁, x₂, y₂}).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at h_empty
  have hedge_ne₁ : ({u₁, u₂, z₁} : Finset V) ≠ {u₂, u₃, z₂} := fun h ↦ by
    have hz₁_mem : z₁ ∈ ({u₂, u₃, z₂} : Finset V) := h ▸ by simp
    rcases mem_insert.mp hz₁_mem with rfl | hrest
    · exact disjoint_left.mp hu (by simp : z₁ ∈ _) (by simp : z₁ ∈ _)
    · rcases mem_insert.mp hrest with rfl | hlast
      · exact disjoint_left.mp hu (by simp : z₁ ∈ _) (by simp : z₁ ∈ _)
      · exact hz₁₂ (mem_singleton.mp hlast)
  refine not_disjoint_p2_pairs hlin h2p2 he₁ he₂ hedge_ne₁
    ⟨u₂, mem_inter.mpr ⟨by simp, by simp⟩⟩
    hf₁ hf₂ (triple_ne_of_pair_ne (by simp) hx hne) ⟨z₃, mem_inter.mpr ⟨by simp, by simp⟩⟩
    (disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
  have hw₁' : w = z₁ ∨ w = z₂ ∨ w ∈ ({u₁, u₂, u₃} : Finset V) := by
    simp only [mem_union, mem_insert, mem_singleton] at hw₁ ⊢; tauto
  have hw₂' : w = z₃ ∨ w ∈ ({x₁, y₁, x₂, y₂} : Finset V) := by
    simp only [mem_union, mem_insert, mem_singleton] at hw₂ ⊢; tauto
  rcases hw₁' with rfl | rfl | hw₁'' <;> rcases hw₂' with hEq | hw₂''
  · exact hz₁₃ hEq
  · exact disjoint_left.mp hx hw₂'' (by simp)
  · exact hz₂₃ hEq
  · exact disjoint_left.mp hx hw₂'' (by simp)
  · exact disjoint_left.mp hu hw₁'' (hEq ▸ by simp)
  · exact disjoint_left.mp h_empty hw₁'' hw₂''

/-- The `2`-uniform link edge set of a vertex `z` outside `S`, consisting of all `2`-element
subsets `p : Finset V` disjoint from `S` with `z ∉ p` and `insert z p ∈ G.edges`. -/
def linkEdgesOf (G : UniformHypergraph 3 V) (S : Finset V) (z : V) : Finset (Finset V) :=
  ((G.incEdges z).filter fun h ↦ Disjoint (h.erase z) S).image (·.erase z)

lemma linkEdgesOf_def (G : UniformHypergraph 3 V) (S : Finset V) (z : V) :
    linkEdgesOf G S z =
      ((G.incEdges z).filter fun h ↦ Disjoint (h.erase z) S).image (·.erase z) := by rfl

@[simp, grind =]
theorem mem_linkEdgesOf_iff {G : UniformHypergraph 3 V} {S : Finset V} {z : V} {p : Finset V} :
    p ∈ linkEdgesOf G S z ↔ #p = 2 ∧ z ∉ p ∧ Disjoint p S ∧ insert z p ∈ G.edges := by
  rw [linkEdgesOf_def, mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    rcases mem_filter.mp hh with ⟨hinc, hdisj⟩
    rcases mem_incEdges_iff.mp hinc with ⟨he, hzh⟩
    exact ⟨by rw [card_erase_of_mem hzh, G.edge_card h he], notMem_erase z h, hdisj,
      by rwa [insert_erase hzh]⟩
  · rintro ⟨hp2, hzp, hdisj, hins⟩
    refine ⟨insert z p, mem_filter.mpr ⟨mem_incEdges_iff.mpr ⟨hins, mem_insert_self z p⟩, ?_⟩,
      erase_insert hzp⟩
    rwa [erase_insert hzp]

/-- Characterization of adjacency in `linkColorGraph G S z` via `linkEdgesOf G S z`. -/
theorem linkColorGraph_adj_iff_mem_linkEdgesOf [Fintype V] {G : UniformHypergraph 3 V}
    {S : Finset V} {z : V} (hz : z ∈ S) {x y : ↥(Sᶜ : Finset V)} :
    (linkColorGraph G S z).Adj x y ↔ ({x.1, y.1} : Finset V) ∈ linkEdgesOf G S z := by
  rw [linkColorGraph_adj, mem_linkEdgesOf_iff]
  have hxS : x.1 ∉ S := mem_compl.mp x.2
  have hyS : y.1 ∉ S := mem_compl.mp y.2
  have hdisj : Disjoint ({x.1, y.1} : Finset V) S := by
    rw [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hxS, hyS⟩
  have hzx : z ≠ x.1 := fun h ↦ hxS (h ▸ hz)
  have hzy : z ≠ y.1 := fun h ↦ hyS (h ▸ hz)
  have hset : insert z ({x.1, y.1} : Finset V) = {x.1, y.1, z} := by
    ext w; simp [or_left_comm, or_comm]
  constructor
  · rintro ⟨hne, _, he⟩
    exact ⟨card_pair (Subtype.coe_ne_coe.mpr hne), by simp [hzx, hzy], hdisj, hset ▸ he⟩
  · rintro ⟨hp2, _, _, hins⟩
    exact ⟨fun h ↦ by subst h; simp at hp2, hz, hset ▸ hins⟩

private lemma injOn_erase_of_subset_incEdges {G : UniformHypergraph 3 V} {z : V}
    {E : Finset (Finset V)} (hE : E ⊆ G.incEdges z) :
    Set.InjOn (·.erase z) (E : Set (Finset V)) := by
  intro h₁ hh₁ h₂ hh₂ hEq
  dsimp only at hEq
  rw [← insert_erase (mem_incEdges_iff.mp (hE hh₁)).2,
    ← insert_erase (mem_incEdges_iff.mp (hE hh₂)).2, hEq]

private lemma pairwiseDisjoint_linkEdgesOf {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (S : Finset V) (z : V) :
    ((linkEdgesOf G S z : Set (Finset V))).PairwiseDisjoint id := by
  intro p₁ hp₁ p₂ hp₂ hne
  rcases mem_linkEdgesOf_iff.mp hp₁ with ⟨_, hz₁, _, he₁⟩
  rcases mem_linkEdgesOf_iff.mp hp₂ with ⟨_, hz₂, _, he₂⟩
  refine disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  have heq := hlin.eq_of_pair_subset he₁ he₂ (by rintro rfl; exact hz₁ hw₁)
    (mem_insert_of_mem hw₁) (mem_insert_self z p₁)
    (mem_insert_of_mem hw₂) (mem_insert_self z p₂)
  rw [← erase_insert hz₁, ← erase_insert hz₂, heq]

private lemma disjoint_linkEdgesOf {G : UniformHypergraph 3 V} (hlin : G.IsLinear) {S : Finset V}
    {z₁ z₂ : V} (hz₁ : z₁ ∈ S) (hz₁₂ : z₁ ≠ z₂) :
    Disjoint (linkEdgesOf G S z₁) (linkEdgesOf G S z₂) := by
  refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  rcases mem_linkEdgesOf_iff.mp hp₁ with ⟨hp2, _, hdisj, he₁⟩
  rcases mem_linkEdgesOf_iff.mp hp₂ with ⟨_, _, _, he₂⟩
  rcases card_eq_two.mp hp2 with ⟨x, y, hxy, rfl⟩
  have heq := hlin.eq_of_pair_subset he₁ he₂ hxy (by simp) (by simp) (by simp) (by simp)
  rcases mem_insert.mp (heq ▸ mem_insert_self z₁ ({x, y} : Finset V)) with hEq | hxy_mem
  · exact hz₁₂ hEq
  · exact disjoint_left.mp hdisj hxy_mem hz₁

private lemma card_filter_inter_nonempty_le_card {F : Finset (Finset V)}
    (hpd : (F : Set (Finset V)).PairwiseDisjoint id) (p : Finset V) :
    #(F.filter fun a ↦ (a ∩ p).Nonempty) ≤ #p := by
  let F' := F.filter fun a ↦ (a ∩ p).Nonempty
  have hpd' : (F' : Set (Finset V)).PairwiseDisjoint (· ∩ p) := fun a ha b hb hab ↦
    (hpd (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab).mono inter_subset_left inter_subset_left
  calc #F' = ∑ _a ∈ F', 1 := by simp
    _ ≤ ∑ a ∈ F', #(a ∩ p) := sum_le_sum fun a ha ↦ card_pos.mpr (mem_filter.mp ha).2
    _ = #(F'.biUnion (· ∩ p)) := (card_biUnion hpd').symm
    _ ≤ #p := card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)

private lemma subset_biUnion_of_card_le_filter_inter {F : Finset (Finset V)}
    (hpd : (F : Set (Finset V)).PairwiseDisjoint id) {p : Finset V}
    (hle : #p ≤ #(F.filter fun a ↦ (a ∩ p).Nonempty)) :
    p ⊆ F.biUnion id := by
  let F' := F.filter fun a ↦ (a ∩ p).Nonempty
  have hpd' : (F' : Set (Finset V)).PairwiseDisjoint (· ∩ p) := fun a ha b hb hab ↦
    (hpd (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab).mono inter_subset_left inter_subset_left
  have hsub : F'.biUnion (· ∩ p) ⊆ p := biUnion_subset.mpr fun _ _ ↦ inter_subset_right
  have hcard : #p ≤ #(F'.biUnion (· ∩ p)) := by
    calc #p ≤ #F' := hle
      _ = ∑ _a ∈ F', 1 := by simp
      _ ≤ ∑ a ∈ F', #(a ∩ p) := sum_le_sum fun a ha ↦ card_pos.mpr (mem_filter.mp ha).2
      _ = #(F'.biUnion (· ∩ p)) := (card_biUnion hpd').symm
  rw [← eq_of_subset_of_card_le hsub hcard]
  exact biUnion_subset.mpr fun a ha _ hx ↦ mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1,
    (mem_inter.mp hx).1⟩

private lemma card_disjoint_le_one_of_two_linkEdges {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {S : Finset V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hz : z₁ ≠ z₂)
    {p₁ p₂ : Finset V} (hp₁ : p₁ ∈ linkEdgesOf G S z₁) (hp₂ : p₂ ∈ linkEdgesOf G S z₁)
    (hp : p₁ ≠ p₂) {F : Finset (Finset V)} (hF : F ⊆ linkEdgesOf G S z₂) :
    #(F.filter fun q ↦ Disjoint (p₁ ∪ p₂) q) ≤ 1 := by
  by_contra hgt
  obtain ⟨q₁, q₂, hq₁, hq₂, hq⟩ := one_lt_card_iff.mp (Nat.lt_of_not_ge hgt)
  rcases mem_filter.mp hq₁ with ⟨hq₁F, hd₁⟩
  rcases mem_filter.mp hq₂ with ⟨hq₂F, hd₂⟩
  rcases mem_linkEdgesOf_iff.mp hp₁ with ⟨hp₁2, _, hp₁S, he₁⟩
  rcases mem_linkEdgesOf_iff.mp hp₂ with ⟨hp₂2, _, hp₂S, he₂⟩
  rcases mem_linkEdgesOf_iff.mp (hF hq₁F) with ⟨hq₁2, _, hq₁S, hf₁⟩
  rcases mem_linkEdgesOf_iff.mp (hF hq₂F) with ⟨hq₂2, _, hq₂S, hf₂⟩
  rcases card_eq_two.mp hp₁2 with ⟨x₁, y₁, _, rfl⟩
  rcases card_eq_two.mp hp₂2 with ⟨x₂, y₂, _, rfl⟩
  rcases card_eq_two.mp hq₁2 with ⟨u₁, v₁, _, rfl⟩
  rcases card_eq_two.mp hq₂2 with ⟨u₂, v₂, _, rfl⟩
  have hsubz : ({z₁, z₂} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨hz₁, singleton_subset_iff.mpr hz₂⟩
  have hx_eq : ({x₁, y₁, x₂, y₂} : Finset V) = ({x₁, y₁} : Finset V) ∪ {x₂, y₂} := by
    ext w; simp; tauto
  have hu_eq : ({u₁, v₁, u₂, v₂} : Finset V) = ({u₁, v₁} : Finset V) ∪ {u₂, v₂} := by
    ext w; simp; tauto
  have hins_z : ∀ a b z : V, insert z ({a, b} : Finset V) = {a, b, z} := by
    intro a b z; ext w; simp [or_left_comm, or_comm]
  have hne := monochromatic_pairs_intersect hlin h2p2 hz
    (hx_eq ▸ (disjoint_union_left.mpr ⟨hp₁S, hp₂S⟩).mono_right hsubz) hp
    (hins_z x₁ y₁ z₁ ▸ he₁) (hins_z x₂ y₂ z₁ ▸ he₂)
    (hu_eq ▸ (disjoint_union_left.mpr ⟨hq₁S, hq₂S⟩).mono_right hsubz) hq
    (hins_z u₁ v₁ z₂ ▸ hf₁) (hins_z u₂ v₂ z₂ ▸ hf₂)
  rw [hx_eq, hu_eq] at hne
  exact hne.ne_empty (disjoint_iff_inter_eq_empty.mp (disjoint_union_right.mpr ⟨hd₁, hd₂⟩))

private lemma card_disjoint_le_one_of_cherry {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {S : Finset V} {z₁ z₂ z₃ : V}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hz₃ : z₃ ∈ S)
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    {p₁ p₂ : Finset V} (hp₁ : p₁ ∈ linkEdgesOf G S z₁) (hp₂ : p₂ ∈ linkEdgesOf G S z₂)
    (hinter : (p₁ ∩ p₂).Nonempty) {F : Finset (Finset V)} (hF : F ⊆ linkEdgesOf G S z₃) :
    #(F.filter fun q ↦ Disjoint (p₁ ∪ p₂) q) ≤ 1 := by
  by_contra hgt
  obtain ⟨q₁, q₂, hq₁, hq₂, hq⟩ := one_lt_card_iff.mp (Nat.lt_of_not_ge hgt)
  rcases mem_filter.mp hq₁ with ⟨hq₁F, hd₁⟩
  rcases mem_filter.mp hq₂ with ⟨hq₂F, hd₂⟩
  rcases hinter with ⟨u₂, hu₂⟩
  rcases mem_inter.mp hu₂ with ⟨hu₂p₁, hu₂p₂⟩
  rcases mem_linkEdgesOf_iff.mp hp₁ with ⟨hp₁2, _, hp₁S, he₁⟩
  rcases mem_linkEdgesOf_iff.mp hp₂ with ⟨hp₂2, _, hp₂S, he₂⟩
  rcases mem_linkEdgesOf_iff.mp (hF hq₁F) with ⟨hq₁2, _, hq₁S, hf₁⟩
  rcases mem_linkEdgesOf_iff.mp (hF hq₂F) with ⟨hq₂2, _, hq₂S, hf₂⟩
  obtain ⟨u₁, her₁⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu₂p₁, hp₁2])
  obtain ⟨u₃, her₂⟩ := card_eq_one.mp (by rw [card_erase_of_mem hu₂p₂, hp₂2])
  have hp₁_eq : p₁ = {u₁, u₂} := by rw [← insert_erase hu₂p₁, her₁]; ext w; simp [or_comm]
  have hp₂_eq : p₂ = {u₂, u₃} := by rw [← insert_erase hu₂p₂, her₂]
  rcases card_eq_two.mp hq₁2 with ⟨x₁, y₁, _, rfl⟩
  rcases card_eq_two.mp hq₂2 with ⟨x₂, y₂, _, rfl⟩
  have hsubz : ({z₁, z₂, z₃} : Finset V) ⊆ S :=
    insert_subset_iff.mpr ⟨hz₁, insert_subset_iff.mpr ⟨hz₂, singleton_subset_iff.mpr hz₃⟩⟩
  have hu_eq : ({u₁, u₂, u₃} : Finset V) = p₁ ∪ p₂ := by rw [hp₁_eq, hp₂_eq]; ext w; simp
  have hx_eq : ({x₁, y₁, x₂, y₂} : Finset V) = ({x₁, y₁} : Finset V) ∪ {x₂, y₂} := by
    ext w; simp; tauto
  have hins_z : ∀ a b z : V, insert z ({a, b} : Finset V) = {a, b, z} := by
    intro a b z; ext w; simp [or_left_comm, or_comm]
  have hne := bicolored_cherry_intersects_monochromatic_pair hlin h2p2 hz₁₂ hz₁₃ hz₂₃
    (hu_eq ▸ (disjoint_union_left.mpr ⟨hp₁S, hp₂S⟩).mono_right hsubz)
    (hins_z u₁ u₂ z₁ ▸ hp₁_eq ▸ he₁) (hins_z u₂ u₃ z₂ ▸ hp₂_eq ▸ he₂)
    (hx_eq ▸ (disjoint_union_left.mpr ⟨hq₁S, hq₂S⟩).mono_right hsubz) hq
    (hins_z x₁ y₁ z₃ ▸ hf₁) (hins_z x₂ y₂ z₃ ▸ hf₂)
  rw [hu_eq, hx_eq] at hne
  exact hne.ne_empty (disjoint_iff_inter_eq_empty.mp (disjoint_union_right.mpr ⟨hd₁, hd₂⟩))

private lemma two_disjoint_false {F : Finset (Finset V)} {U q₁ q₂ : Finset V}
    (hle : #(F.filter fun q ↦ Disjoint U q) ≤ 1)
    (hq₁ : q₁ ∈ F) (hq₂ : q₂ ∈ F) (hne : q₁ ≠ q₂)
    (hd₁ : Disjoint U q₁) (hd₂ : Disjoint U q₂) : False := by
  have hsub : ({q₁, q₂} : Finset (Finset V)) ⊆ F.filter (fun q ↦ Disjoint U q) := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq'
    · exact mem_filter.mpr ⟨hq₁, hd₁⟩
    · exact mem_filter.mpr ⟨mem_singleton.mp hq' ▸ hq₂, mem_singleton.mp hq' ▸ hd₂⟩
  have h2 : 2 ≤ #(F.filter fun q ↦ Disjoint U q) := (card_pair hne) ▸ card_le_card hsub
  omega

/-! ### 2. Vertex Degree Bounds via Link Matchings -/

private lemma five_vs_three_linkEdges_false {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {v u : V} (huv : u ≠ v)
    {A B : Finset (Finset V)}
    (hA_sub : A ⊆ linkEdgesOf G {v, u} v) (hA_card : #A = 5)
    (hB_sub : B ⊆ linkEdgesOf G {v, u} u) (hB_card : #B = 3) : False := by
  obtain ⟨b₁, B₁, hb₁_not, rfl, hB₁_card⟩ := card_eq_succ.mp hB_card
  obtain ⟨b₂, B₂, hb₂_not, rfl, hB₂_card⟩ := card_eq_succ.mp hB₁_card
  obtain ⟨b₃, rfl⟩ := card_eq_one.mp hB₂_card
  let B₀ : Finset (Finset V) := insert b₁ (insert b₂ {b₃})
  have hb₁B : b₁ ∈ B₀ := by simp [B₀]
  have hb₂B : b₂ ∈ B₀ := by simp [B₀]
  have hb₃B : b₃ ∈ B₀ := by simp [B₀]
  have hb₁₂ : b₁ ≠ b₂ := fun h ↦ hb₁_not (h ▸ by simp)
  have hb₁₃ : b₁ ≠ b₃ := fun h ↦ hb₁_not (h ▸ by simp)
  have hb₂₃ : b₂ ≠ b₃ := fun h ↦ hb₂_not (h ▸ by simp)
  have hpdA := (pairwiseDisjoint_linkEdgesOf hlin {v, u} v).subset hA_sub
  let hits (b : Finset V) : Finset (Finset V) := A.filter fun a ↦ (a ∩ b).Nonempty
  have hle2 : ∀ b ∈ B₀, #(hits b) ≤ 2 := fun b hb ↦
    (card_filter_inter_nonempty_le_card hpdA b).trans_eq (mem_linkEdgesOf_iff.mp (hB_sub hb)).1
  have hpair_disj : ∀ x ∈ B₀, ∀ y ∈ B₀,
      x ≠ y → #(hits x) = 2 ∧ #(hits y) = 2 ∧ Disjoint (hits x) (hits y) := by
    intro x hx y hy hxy
    have hdisj_le := card_disjoint_le_one_of_two_linkEdges hlin h2p2 (by simp) (by simp) huv
      (hB_sub hx) (hB_sub hy) hxy hA_sub
    have hunion_eq : A.filter (fun a ↦ ¬ Disjoint (x ∪ y) a) = hits x ∪ hits y := by
      ext a
      simp only [hits, mem_filter, mem_union, not_disjoint_iff_nonempty_inter,
        Finset.Nonempty, mem_inter]
      grind
    have hpart := card_filter_add_card_filter_not (s := A) (fun a ↦ Disjoint (x ∪ y) a)
    rw [hunion_eq, hA_card] at hpart
    have hadd := card_union_add_card_inter (hits x) (hits y)
    have hx2 := hle2 x hx
    have hy2 := hle2 y hy
    have hinter0 : #(hits x ∩ hits y) = 0 := by omega
    exact ⟨by omega, by omega, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hinter0)⟩
  obtain ⟨hc₁, hc₂, hd₁₂⟩ := hpair_disj b₁ hb₁B b₂ hb₂B hb₁₂
  obtain ⟨_, hc₃, hd₁₃⟩ := hpair_disj b₁ hb₁B b₃ hb₃B hb₁₃
  obtain ⟨_, _, hd₂₃⟩ := hpair_disj b₂ hb₂B b₃ hb₃B hb₂₃
  have hsubA : hits b₁ ∪ hits b₂ ∪ hits b₃ ⊆ A :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h6 : #(hits b₁ ∪ hits b₂ ∪ hits b₃) = 6 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩),
      card_union_of_disjoint hd₁₂, hc₁, hc₂, hc₃]
  have hle5 : #(hits b₁ ∪ hits b₂ ∪ hits b₃) ≤ 5 := hA_card ▸ card_le_card hsubA
  omega

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, if a vertex `v` satisfies
`6 ≤ G.degree v` and `u ≠ v` is adjacent to `v` in `G`, then `G.degree u ≤ 3`. -/
theorem degree_le_three_of_adj_of_six_le_degree {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {v u : V}
    (hdeg : 6 ≤ G.degree v) (huv : u ≠ v) (hadj : G.toHypergraph.Adj v u) :
    G.degree u ≤ 3 := by
  by_contra hgt
  rcases hadj with ⟨eS, heS, hvS, huS⟩
  rw [UniformHypergraph.toHypergraph_edgeSet] at heS
  rcases heS with ⟨e₀, he₀, rfl⟩
  have hve₀ : v ∈ e₀ := hvS
  have hue₀ : u ∈ e₀ := huS
  have hcard_link : ∀ z w : V, z ≠ w → ({z, w} : Finset V) = {v, u} → z ∈ e₀ → w ∈ e₀ →
      G.degree z - 1 ≤ #(linkEdgesOf G {v, u} z) := by
    intro z w hzw hpair hze₀ hwe₀
    have he₀_inc : e₀ ∈ G.incEdges z := mem_incEdges_iff.mpr ⟨he₀, hze₀⟩
    have hsub : ((G.incEdges z).erase e₀).image (·.erase z) ⊆ linkEdgesOf G {v, u} z := by
      intro p hp
      rcases mem_image.mp hp with ⟨h, hh, rfl⟩
      rcases mem_erase.mp hh with ⟨hne_e₀, hinc⟩
      rcases mem_incEdges_iff.mp hinc with ⟨hh_ed, hzh⟩
      refine mem_image.mpr ⟨h, mem_filter.mpr ⟨hinc, ?_⟩, rfl⟩
      rw [← hpair]
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases mem_erase.mp hx₁ with ⟨hxz, hxh⟩
      rcases mem_insert.mp hx₂ with rfl | hxw
      · exact hxz rfl
      · rw [mem_singleton.mp hxw] at hxh
        exact hne_e₀ (hlin.eq_of_pair_subset hh_ed he₀ hzw hzh hxh hze₀ hwe₀)
    have hinj := injOn_erase_of_subset_incEdges (erase_subset e₀ (G.incEdges z))
    calc G.degree z - 1
        = #((G.incEdges z).erase e₀) := by rw [card_erase_of_mem he₀_inc, degree_def]
      _ = #(((G.incEdges z).erase e₀).image (·.erase z)) := (card_image_of_injOn hinj).symm
      _ ≤ #(linkEdgesOf G {v, u} z) := card_le_card hsub
  obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq
    ((by omega : 5 ≤ G.degree v - 1).trans (hcard_link v u huv.symm rfl hve₀ hue₀))
  obtain ⟨B, hB_sub, hB_card⟩ := exists_subset_card_eq
    ((by omega : 3 ≤ G.degree u - 1).trans
      (hcard_link u v huv (by ext x; simp [or_comm]) hue₀ hve₀))
  exact five_vs_three_linkEdges_false hlin h2p2 huv hA_sub hA_card hB_sub hB_card

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, if a vertex `v` satisfies
`5 ≤ G.degree v` and `u ≠ v` is not adjacent to `v` in `G`, then `G.degree u ≤ 2`. -/
theorem degree_le_two_of_not_adj_of_five_le_degree {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {v u : V}
    (hdeg : 5 ≤ G.degree v) (huv : u ≠ v) (hnadj : ¬ G.toHypergraph.Adj v u) :
    G.degree u ≤ 2 := by
  by_contra hgt
  have hcard_link : ∀ z w : V, ({z, w} : Finset V) = {v, u} →
      (∀ h ∈ G.edges, ¬ (z ∈ h ∧ w ∈ h)) → G.degree z ≤ #(linkEdgesOf G {v, u} z) := by
    intro z w hpair hno
    have hsub : (G.incEdges z).image (·.erase z) ⊆ linkEdgesOf G {v, u} z := by
      intro p hp
      rcases mem_image.mp hp with ⟨h, hinc, rfl⟩
      rcases mem_incEdges_iff.mp hinc with ⟨hh_ed, hzh⟩
      refine mem_image.mpr ⟨h, mem_filter.mpr ⟨hinc, ?_⟩, rfl⟩
      rw [← hpair]
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases mem_erase.mp hx₁ with ⟨hxz, hxh⟩
      rcases mem_insert.mp hx₂ with rfl | hxw
      · exact hxz rfl
      · exact hno h hh_ed ⟨hzh, mem_singleton.mp hxw ▸ hxh⟩
    have hinj := injOn_erase_of_subset_incEdges (Subset.refl (G.incEdges z))
    calc G.degree z = #((G.incEdges z).image (·.erase z)) := by
          rw [card_image_of_injOn hinj, degree_def]
      _ ≤ #(linkEdgesOf G {v, u} z) := card_le_card hsub
  have hno_vu : ∀ h ∈ G.edges, ¬ (v ∈ h ∧ u ∈ h) := fun h hh ⟨hvh, huh⟩ ↦
    hnadj ⟨(h : Set V), UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr hh, hvh, huh⟩
  obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq
    (hdeg.trans (hcard_link v u rfl hno_vu))
  obtain ⟨B, hB_sub, hB_card⟩ := exists_subset_card_eq
    ((by omega : 3 ≤ G.degree u).trans (hcard_link u v (by ext x; simp [or_comm])
      fun h hh ⟨huh, hvh⟩ ↦ hno_vu h hh ⟨hvh, huh⟩))
  exact five_vs_three_linkEdges_false hlin h2p2 huv hA_sub hA_card hB_sub hB_card

/-! ### 3. Alternating Red-Green `C_8` and Blue Chords -/

private lemma exists_inter_of_card_four {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {S : Finset V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hz : z₁ ≠ z₂)
    {F₁ F₂ : Finset (Finset V)} (hF₁ : F₁ ⊆ linkEdgesOf G S z₁) (hc₁ : 2 ≤ #F₁)
    (hF₂ : F₂ ⊆ linkEdgesOf G S z₂) (hc₂ : #F₂ = 4) {p₁ : Finset V} (hp₁ : p₁ ∈ F₁) :
    ∃ q ∈ F₂, (p₁ ∩ q).Nonempty := by
  by_contra hno
  push Not at hno
  obtain ⟨p₂, hp₂_er⟩ := card_pos.mp (by rw [card_erase_of_mem hp₁]; omega : 0 < #(F₁.erase p₁))
  rcases mem_erase.mp hp₂_er with ⟨hp₂₁, hp₂⟩
  have hpd₂ := (pairwiseDisjoint_linkEdgesOf hlin S z₂).subset hF₂
  have hp₂_card := (mem_linkEdgesOf_iff.mp (hF₁ hp₂)).1
  have hhit_le : #(F₂.filter fun q ↦ ¬ Disjoint (p₁ ∪ p₂) q) ≤ 2 := by
    have heq : F₂.filter (fun q ↦ ¬ Disjoint (p₁ ∪ p₂) q) =
        F₂.filter (fun q ↦ (q ∩ p₂).Nonempty) := by
      ext q
      simp only [mem_filter, not_disjoint_iff_nonempty_inter]
      refine and_congr_right fun hq ↦ ?_
      have hd₁ : p₁ ∩ q = ∅ := hno q hq
      simp only [Finset.Nonempty, mem_inter, mem_union]
      refine ⟨fun ⟨w, hw₁₂, hwq⟩ ↦ ⟨w, hwq, hw₁₂.resolve_left fun hwp₁ ↦ ?_⟩,
        fun ⟨w, hwq, hwp₂⟩ ↦ ⟨w, Or.inr hwp₂, hwq⟩⟩
      exact notMem_empty w (hd₁ ▸ mem_inter.mpr ⟨hwp₁, hwq⟩)
    rw [heq]
    exact (card_filter_inter_nonempty_le_card hpd₂ p₂).trans_eq hp₂_card
  have hdisj_le := card_disjoint_le_one_of_two_linkEdges hlin h2p2 hz₁ hz₂ hz
    (hF₁ hp₁) (hF₁ hp₂) hp₂₁.symm hF₂
  have hpart := card_filter_add_card_filter_not (s := F₂) (fun q ↦ Disjoint (p₁ ∪ p₂) q)
  omega

private lemma exists_inter_three_of_four_four_three {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {S : Finset V} {z₁ z₂ z₃ : V}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hz₃ : z₃ ∈ S)
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    {F₁ F₂ F₃ : Finset (Finset V)} (hF₁ : F₁ ⊆ linkEdgesOf G S z₁) (hc₁ : #F₁ = 4)
    (hF₂ : F₂ ⊆ linkEdgesOf G S z₂) (hc₂ : #F₂ = 4)
    (hF₃ : F₃ ⊆ linkEdgesOf G S z₃) (hc₃ : #F₃ = 3) {p₁ : Finset V} (hp₁ : p₁ ∈ F₁) :
    ∃ q ∈ F₃, (p₁ ∩ q).Nonempty := by
  by_contra hno
  push Not at hno
  obtain ⟨p₂, hp₂, hinter⟩ := exists_inter_of_card_four hlin h2p2 hz₁ hz₂ hz₁₂
    hF₁ (by omega) hF₂ hc₂ hp₁
  rcases hinter with ⟨w₀, hw₀⟩
  rcases mem_inter.mp hw₀ with ⟨hw₀₁, hw₀₂⟩
  have hrem_le : #(p₂ \ p₁) ≤ 1 := by
    have hsub : p₂ \ p₁ ⊆ p₂.erase w₀ := fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ (mem_sdiff.mp hx).2 (h ▸ hw₀₁), (mem_sdiff.mp hx).1⟩
    exact (card_le_card hsub).trans_eq
      (by rw [card_erase_of_mem hw₀₂, (mem_linkEdgesOf_iff.mp (hF₂ hp₂)).1])
  have hpd₃ := (pairwiseDisjoint_linkEdgesOf hlin S z₃).subset hF₃
  have hhit_le : #(F₃.filter fun q ↦ ¬ Disjoint (p₁ ∪ p₂) q) ≤ 1 := by
    have hsub : F₃.filter (fun q ↦ ¬ Disjoint (p₁ ∪ p₂) q) ⊆
        F₃.filter (fun q ↦ (q ∩ (p₂ \ p₁)).Nonempty) := by
      intro q hq
      rcases mem_filter.mp hq with ⟨hq₃, hnd⟩
      rcases not_disjoint_iff_nonempty_inter.mp hnd with ⟨w, hw⟩
      rcases mem_inter.mp hw with ⟨hw₁₂, hwq⟩
      have hwp₁ : w ∉ p₁ := fun h ↦ notMem_empty w (hno q hq₃ ▸ mem_inter.mpr ⟨h, hwq⟩)
      exact mem_filter.mpr ⟨hq₃, w, mem_inter.mpr ⟨hwq, mem_sdiff.mpr
        ⟨(mem_union.mp hw₁₂).resolve_left hwp₁, hwp₁⟩⟩⟩
    exact (card_le_card hsub).trans ((card_filter_inter_nonempty_le_card hpd₃ _).trans hrem_le)
  have hdisj_le := card_disjoint_le_one_of_cherry hlin h2p2 hz₁ hz₂ hz₃ hz₁₂ hz₁₃ hz₂₃
    (hF₁ hp₁) (hF₂ hp₂) ⟨w₀, mem_inter.mpr ⟨hw₀₁, hw₀₂⟩⟩ hF₃
  have hpart := card_filter_add_card_filter_not (s := F₃) (fun q ↦ Disjoint (p₁ ∪ p₂) q)
  omega

private lemma cherry_subset_biUnion_of_card_four {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {S : Finset V} {z₁ z₂ z₃ : V}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) (hz₃ : z₃ ∈ S)
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    {p₁ p₂ : Finset V} (hp₁ : p₁ ∈ linkEdgesOf G S z₁) (hp₂ : p₂ ∈ linkEdgesOf G S z₂)
    (hinter : (p₁ ∩ p₂).Nonempty) {F₃ : Finset (Finset V)}
    (hF₃ : F₃ ⊆ linkEdgesOf G S z₃) (hc₃ : #F₃ = 4) :
    p₁ ∪ p₂ ⊆ F₃.biUnion id := by
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦
    disjoint_left.mp (disjoint_linkEdgesOf hlin hz₁ hz₁₂) hp₁ (h ▸ hp₂)
  have hp₁2 := (mem_linkEdgesOf_iff.mp hp₁).1
  have hp₂2 := (mem_linkEdgesOf_iff.mp hp₂).1
  have hi_pos : 1 ≤ #(p₁ ∩ p₂) := card_pos.mpr hinter
  have hi_lt : #(p₁ ∩ p₂) < 2 := by
    by_contra hge
    exact hp₁₂ ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega)))
  have hunion_card : #(p₁ ∪ p₂) = 3 := by have := card_union_add_card_inter p₁ p₂; omega
  have hdisj_le := card_disjoint_le_one_of_cherry hlin h2p2 hz₁ hz₂ hz₃ hz₁₂ hz₁₃ hz₂₃
    hp₁ hp₂ hinter hF₃
  have hpart := card_filter_add_card_filter_not (s := F₃) (fun q ↦ Disjoint (p₁ ∪ p₂) q)
  have heq_f : F₃.filter (fun q ↦ ¬ Disjoint (p₁ ∪ p₂) q) =
      F₃.filter (fun q ↦ (q ∩ (p₁ ∪ p₂)).Nonempty) := by
    ext q
    simp only [mem_filter, not_disjoint_iff_nonempty_inter]
    exact and_congr_right fun _ ↦ by rw [inter_comm]
  rw [heq_f] at hpart
  exact subset_biUnion_of_card_le_filter_inter
    ((pairwiseDisjoint_linkEdgesOf hlin S z₃).subset hF₃) (by omega)

private lemma exists_cycle8_of_two_matchings {R_edges G_edges : Finset (Finset V)} {W : Finset V}
    (hR_card : #R_edges = 4) (hR_two : ∀ r ∈ R_edges, #r = 2)
    (hR_pd : (R_edges : Set (Finset V)).PairwiseDisjoint id) (hR_W : R_edges.biUnion id = W)
    (hG_card : #G_edges = 4) (hG_two : ∀ g ∈ G_edges, #g = 2)
    (hG_pd : (G_edges : Set (Finset V)).PairwiseDisjoint id) (hG_W : G_edges.biUnion id = W)
    (hRG_disj : Disjoint R_edges G_edges)
    (hno_c4 : ∀ r₁ ∈ R_edges, ∀ r₂ ∈ R_edges, r₁ ≠ r₂ →
      ∀ g₁ ∈ G_edges, ∀ g₂ ∈ G_edges, g₁ ≠ g₂ → ¬ (g₁ ∪ g₂ ⊆ r₁ ∪ r₂)) :
    ∃ cyc : Fin 8 ↪ V,
      univ.map cyc = W ∧
      R_edges = {{cyc 0, cyc 1}, {cyc 2, cyc 3}, {cyc 4, cyc 5}, {cyc 6, cyc 7}} ∧
      G_edges = {{cyc 1, cyc 2}, {cyc 3, cyc 4}, {cyc 5, cyc 6}, {cyc 7, cyc 0}} := by
  have hW_card : #W = 8 := by
    rw [← hR_W, card_biUnion hR_pd]
    calc ∑ r ∈ R_edges, #r = ∑ _r ∈ R_edges, 2 := sum_congr rfl fun r hr ↦ hR_two r hr
      _ = 8 := by simp [hR_card]
  have partner : ∀ (M : Finset (Finset V)), (∀ e ∈ M, #e = 2) → M.biUnion id = W →
      ∀ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ({x, y} : Finset V) ∈ M := by
    intro M htwo hMW x hx
    rw [← hMW, mem_biUnion] at hx
    rcases hx with ⟨e, heM, hxe⟩
    dsimp only [id_eq] at hxe
    obtain ⟨y, hy_er⟩ := card_eq_one.mp (by rw [card_erase_of_mem hxe, htwo e heM])
    have he_eq : e = {x, y} := by rw [← insert_erase hxe, hy_er]
    have hxy : x ≠ y := by rintro rfl; exact notMem_erase x e (hy_er ▸ by simp)
    have hyW : y ∈ W := hMW ▸ mem_biUnion.mpr ⟨e, heM, he_eq ▸ by simp⟩
    exact ⟨y, hyW, hxy, he_eq ▸ heM⟩
  have disj_pair : ∀ {M : Finset (Finset V)} {x y a b : V},
      (M : Set (Finset V)).PairwiseDisjoint id → ({a, b} : Finset V) ∈ M →
      ({x, y} : Finset V) ∈ M → x ≠ a → x ≠ b →
      ({x, y} : Finset V) ≠ {a, b} ∧ y ≠ a ∧ y ≠ b := by
    intro M x y a b hpd hab hxy hxa hxb
    have hne : ({x, y} : Finset V) ≠ {a, b} := fun h ↦ by
      rcases mem_insert.mp (h ▸ mem_insert_self x ({y} : Finset V)) with rfl | hxb'
      · exact hxa rfl
      · exact hxb (mem_singleton.mp hxb')
    have hd := hpd hxy hab hne
    exact ⟨hne,
      fun hya ↦ disjoint_left.mp hd (by simp : y ∈ _) (hya ▸ by simp),
      fun hyb ↦ disjoint_left.mp hd (by simp : y ∈ _) (hyb ▸ by simp)⟩
  have fourth_sdiff : ∀ {M : Finset (Finset V)} {e₀ e₁ e₂ : Finset V},
      #M = 4 → (M : Set (Finset V)).PairwiseDisjoint id → M.biUnion id = W →
      e₀ ∈ M → e₁ ∈ M → e₂ ∈ M → e₀ ≠ e₁ → e₀ ≠ e₂ → e₁ ≠ e₂ →
      W \ (e₀ ∪ e₁ ∪ e₂) ∈ M := by
    intro M e₀ e₁ e₂ hcM hpd hMW he₀ he₁ he₂ h01 h02 h12
    have hcard_er : #(((M.erase e₀).erase e₁).erase e₂) = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨h12.symm, mem_erase.mpr ⟨h02.symm, he₂⟩⟩),
        card_erase_of_mem (mem_erase.mpr ⟨h01.symm, he₁⟩), card_erase_of_mem he₀, hcM]
    obtain ⟨e₃, he₃_eq⟩ := card_eq_one.mp hcard_er
    have he₃_er : e₃ ∈ ((M.erase e₀).erase e₁).erase e₂ := he₃_eq ▸ mem_singleton_self e₃
    rcases mem_erase.mp he₃_er with ⟨he₃₂, he₃_er'⟩
    rcases mem_erase.mp he₃_er' with ⟨he₃₁, he₃_er''⟩
    rcases mem_erase.mp he₃_er'' with ⟨he₃₀, he₃M⟩
    have hdisj₃ : Disjoint (e₀ ∪ e₁ ∪ e₂) e₃ :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr
        ⟨hpd he₀ he₃M he₃₀.symm, hpd he₁ he₃M he₃₁.symm⟩, hpd he₂ he₃M he₃₂.symm⟩
    have hW_union : W = (e₀ ∪ e₁ ∪ e₂) ∪ e₃ := by
      have hM_eq : M = insert e₀ (insert e₁ (insert e₂ {e₃})) := by
        refine (eq_of_subset_of_card_le ?_ ?_).symm
        · intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        · rw [card_insert_of_notMem (by simp [h01, h02, he₃₀.symm]),
            card_insert_of_notMem (by simp [h12, he₃₁.symm]),
            card_insert_of_notMem (by simp [he₃₂.symm]), card_singleton, hcM]
      rw [← hMW, hM_eq]
      ext w; simp
    have he₃_sdiff : W \ (e₀ ∪ e₁ ∪ e₂) = e₃ := by
      ext w
      rw [hW_union, mem_sdiff]
      exact ⟨fun ⟨hw, hnot⟩ ↦ (mem_union.mp hw).resolve_left hnot,
        fun hw₃ ↦ ⟨mem_union_right _ hw₃, disjoint_right.mp hdisj₃ hw₃⟩⟩
    exact he₃_sdiff ▸ he₃M
  obtain ⟨r₀, hr₀⟩ := card_pos.mp (by omega : 0 < #R_edges)
  rcases card_eq_two.mp (hR_two r₀ hr₀) with ⟨v₀, v₁, hv₀₁, rfl⟩
  have hv₀W : v₀ ∈ W := hR_W ▸ mem_biUnion.mpr ⟨{v₀, v₁}, hr₀, by simp⟩
  have hv₁W : v₁ ∈ W := hR_W ▸ mem_biUnion.mpr ⟨{v₀, v₁}, hr₀, by simp⟩
  obtain ⟨v₂, hv₂W, hv₁₂, hg₀⟩ := partner G_edges hG_two hG_W v₁ hv₁W
  have hv₂₀ : v₂ ≠ v₀ := fun h ↦ disjoint_left.mp hRG_disj hr₀ (by simpa [h, pair_comm] using hg₀)
  obtain ⟨v₃, hv₃W, hv₂₃, hr₁⟩ := partner R_edges hR_two hR_W v₂ hv₂W
  obtain ⟨hr₁₀, hv₃₀, hv₃₁⟩ := disj_pair hR_pd hr₀ hr₁ hv₂₀ hv₁₂.symm
  obtain ⟨v₄, hv₄W, hv₃₄, hg₁⟩ := partner G_edges hG_two hG_W v₃ hv₃W
  obtain ⟨hg₁₀, hv₄₁, hv₄₂⟩ := disj_pair hG_pd hg₀ hg₁ hv₃₁ hv₂₃.symm
  have hv₄₀ : v₄ ≠ v₀ := fun h ↦ hno_c4 {v₀, v₁} hr₀ {v₂, v₃} hr₁ hr₁₀.symm
    {v₁, v₂} hg₀ {v₃, v₄} hg₁ hg₁₀.symm (by subst h; intro w hw; simp at hw ⊢; tauto)
  obtain ⟨v₅, hv₅W, hv₄₅, hr₂⟩ := partner R_edges hR_two hR_W v₄ hv₄W
  obtain ⟨hr₂₀, hv₅₀, hv₅₁⟩ := disj_pair hR_pd hr₀ hr₂ hv₄₀ hv₄₁
  obtain ⟨hr₂₁, hv₅₂, hv₅₃⟩ := disj_pair hR_pd hr₁ hr₂ hv₄₂ hv₃₄.symm
  obtain ⟨v₆, hv₆W, hv₅₆, hg₂⟩ := partner G_edges hG_two hG_W v₅ hv₅W
  obtain ⟨hg₂₀, hv₆₁, hv₆₂⟩ := disj_pair hG_pd hg₀ hg₂ hv₅₁ hv₅₂
  obtain ⟨hg₂₁, hv₆₃, hv₆₄⟩ := disj_pair hG_pd hg₁ hg₂ hv₅₃ hv₄₅.symm
  have hv₆₀ : v₆ ≠ v₀ := by
    intro hv₆
    have hg₂' : ({v₅, v₀} : Finset V) ∈ G_edges := hv₆ ▸ hg₂
    have hg₂₀' : ({v₅, v₀} : Finset V) ≠ {v₁, v₂} := hv₆ ▸ hg₂₀
    have hg₂₁' : ({v₅, v₀} : Finset V) ≠ {v₃, v₄} := hv₆ ▸ hg₂₁
    have hU_eq : ({v₀, v₁} : Finset V) ∪ {v₂, v₃} ∪ {v₄, v₅} =
        ({v₁, v₂} : Finset V) ∪ {v₃, v₄} ∪ {v₅, v₀} := by ext w; simp; tauto
    have hr₃M := fourth_sdiff hR_card hR_pd hR_W hr₀ hr₁ hr₂ hr₁₀.symm hr₂₀.symm hr₂₁.symm
    have hg₃M := fourth_sdiff hG_card hG_pd hG_W hg₀ hg₁ hg₂' hg₁₀.symm hg₂₀'.symm hg₂₁'.symm
    exact disjoint_left.mp hRG_disj hr₃M (hU_eq ▸ hg₃M)
  obtain ⟨v₇, hv₇W, hv₆₇, hr₃⟩ := partner R_edges hR_two hR_W v₆ hv₆W
  obtain ⟨hr₃₀, hv₇₀, hv₇₁⟩ := disj_pair hR_pd hr₀ hr₃ hv₆₀ hv₆₁
  obtain ⟨hr₃₁, hv₇₂, hv₇₃⟩ := disj_pair hR_pd hr₁ hr₃ hv₆₂ hv₆₃
  obtain ⟨hr₃₂, hv₇₄, hv₇₅⟩ := disj_pair hR_pd hr₂ hr₃ hv₆₄ hv₅₆.symm
  obtain ⟨v₈, hv₈W, hv₇₈, hg₃⟩ := partner G_edges hG_two hG_W v₇ hv₇W
  obtain ⟨hg₃₀, hv₈₁, hv₈₂⟩ := disj_pair hG_pd hg₀ hg₃ hv₇₁ hv₇₂
  obtain ⟨hg₃₁, hv₈₃, hv₈₄⟩ := disj_pair hG_pd hg₁ hg₃ hv₇₃ hv₇₄
  obtain ⟨hg₃₂, hv₈₅, hv₈₆⟩ := disj_pair hG_pd hg₂ hg₃ hv₇₅ hv₆₇.symm
  let L : List V := [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  have hnodup_rev : L.reverse.Nodup := by
    have hrev : L.reverse = [v₇, v₆, v₅, v₄, v₃, v₂, v₁, v₀] := rfl
    rw [hrev, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons,
      List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_singleton v₀⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
    · exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                       · exact hv₆₇ rfl
                       · exact hv₇₅ rfl
                       · exact hv₇₄ rfl
                       · exact hv₇₃ rfl
                       · exact hv₇₂ rfl
                       · exact hv₇₁ rfl
                       · exact hv₇₀ rfl
    · exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl
                       · exact hv₅₆ rfl
                       · exact hv₆₄ rfl
                       · exact hv₆₃ rfl
                       · exact hv₆₂ rfl
                       · exact hv₆₁ rfl
                       · exact hv₆₀ rfl
    · exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl
                       · exact hv₄₅ rfl
                       · exact hv₅₃ rfl
                       · exact hv₅₂ rfl
                       · exact hv₅₁ rfl
                       · exact hv₅₀ rfl
    · exact fun h ↦ by rcases h with rfl | rfl | rfl | rfl
                       · exact hv₃₄ rfl
                       · exact hv₄₂ rfl
                       · exact hv₄₁ rfl
                       · exact hv₄₀ rfl
    · exact fun h ↦ by rcases h with rfl | rfl | rfl
                       · exact hv₂₃ rfl
                       · exact hv₃₁ rfl
                       · exact hv₃₀ rfl
    · exact fun h ↦ by rcases h with rfl | rfl
                       · exact hv₁₂ rfl
                       · exact hv₂₀ rfl
    · exact hv₀₁.symm
  have hnodup : L.Nodup := List.nodup_reverse.mp hnodup_rev
  let cyc : Fin 8 ↪ V := ⟨fun i ↦ L[i.1],
    fun i j hij ↦ Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnodup) hij))⟩
  have hmap_sub : univ.map cyc ⊆ W := by
    intro w hw; rcases mem_map.mp hw with ⟨i, _, rfl⟩
    fin_cases i <;> dsimp [cyc, L] <;> assumption
  have hmap_W : univ.map cyc = W :=
    eq_of_subset_of_card_le hmap_sub (by rw [card_map, card_univ, Fintype.card_fin, hW_card])
  have hv₈_eq : v₈ = v₀ := by
    rcases mem_map.mp (hmap_W.symm ▸ hv₈W) with ⟨i, _, hi⟩
    fin_cases i <;> dsimp [cyc, L] at hi
    · exact hi.symm
    · exact (hv₈₁ hi.symm).elim
    · exact (hv₈₂ hi.symm).elim
    · exact (hv₈₃ hi.symm).elim
    · exact (hv₈₄ hi.symm).elim
    · exact (hv₈₅ hi.symm).elim
    · exact (hv₈₆ hi.symm).elim
    · exact (hv₇₈ hi).elim
  have hR_eq : R_edges = {{cyc 0, cyc 1}, {cyc 2, cyc 3}, {cyc 4, cyc 5}, {cyc 6, cyc 7}} := by
    change R_edges = {{v₀, v₁}, {v₂, v₃}, {v₄, v₅}, {v₆, v₇}}
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hr₁₀.symm, hr₂₀.symm, hr₃₀.symm]),
        card_insert_of_notMem (by simp [hr₂₁.symm, hr₃₁.symm]),
        card_insert_of_notMem (by simp [hr₃₂.symm]), card_singleton, hR_card]
  have hG_eq : G_edges = {{cyc 1, cyc 2}, {cyc 3, cyc 4}, {cyc 5, cyc 6}, {cyc 7, cyc 0}} := by
    change G_edges = {{v₁, v₂}, {v₃, v₄}, {v₅, v₆}, {v₇, v₀}}
    rw [← hv₈_eq]
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem (by simp [hg₁₀.symm, hg₂₀.symm, hg₃₀.symm]),
        card_insert_of_notMem (by simp [hg₂₁.symm, hg₃₁.symm]),
        card_insert_of_notMem (by simp [hg₃₂.symm]), card_singleton, hG_card]
  exact ⟨cyc, hmap_W, hR_eq, hG_eq⟩

/-- Given pairwise-distinct vertices `a, b, c` in a `2 P_2`-free linear `3`-uniform hypergraph `G`
together with `4` link edges `R_edges` of `a`, `4` link edges `G_edges` of `b`, and `3` link edges
`B_edges` of `c` outside `{a, b, c}`, `R_edges` and `G_edges` form an alternating `8`-cycle
`cyc : Fin 8 ↪ V` in `V \ {a, b, c}` and every edge of `B_edges` is a chord of this `8`-cycle. -/
theorem redGreen_cycle8_and_blue_chords {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {R_edges G_edges B_edges : Finset (Finset V)}
    (hR_sub : R_edges ⊆ linkEdgesOf G {a, b, c} a) (hR_card : #R_edges = 4)
    (hG_sub : G_edges ⊆ linkEdgesOf G {a, b, c} b) (hG_card : #G_edges = 4)
    (hB_sub : B_edges ⊆ linkEdgesOf G {a, b, c} c) (hB_card : #B_edges = 3) :
    ∃ cyc : Fin 8 ↪ V,
      (∀ i : Fin 8, cyc i ∉ ({a, b, c} : Finset V)) ∧
      R_edges = {{cyc 0, cyc 1}, {cyc 2, cyc 3}, {cyc 4, cyc 5}, {cyc 6, cyc 7}} ∧
      G_edges = {{cyc 1, cyc 2}, {cyc 3, cyc 4}, {cyc 5, cyc 6}, {cyc 7, cyc 0}} ∧
      ∀ f ∈ B_edges, f ⊆ univ.map cyc ∧ f ∉ R_edges ∪ G_edges := by
  let S : Finset V := {a, b, c}
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcS : c ∈ S := by simp [S]
  have hR_two : ∀ r ∈ R_edges, #r = 2 := fun r hr ↦ (mem_linkEdgesOf_iff.mp (hR_sub hr)).1
  have hG_two : ∀ g ∈ G_edges, #g = 2 := fun g hg ↦ (mem_linkEdgesOf_iff.mp (hG_sub hg)).1
  have hR_pd := (pairwiseDisjoint_linkEdgesOf hlin S a).subset hR_sub
  have hG_pd := (pairwiseDisjoint_linkEdgesOf hlin S b).subset hG_sub
  have hRG_disj := (disjoint_linkEdgesOf hlin haS hab).mono hR_sub hG_sub
  have hBR_disj := (disjoint_linkEdgesOf hlin hcS hac.symm).mono hB_sub hR_sub
  have hBG_disj := (disjoint_linkEdgesOf hlin hcS hbc.symm).mono hB_sub hG_sub
  have hWR_card : #(R_edges.biUnion id) = 8 := by
    rw [card_biUnion hR_pd]
    calc ∑ r ∈ R_edges, #r = ∑ _r ∈ R_edges, 2 := sum_congr rfl fun r hr ↦ hR_two r hr
      _ = 8 := by simp [hR_card]
  have hWG_card : #(G_edges.biUnion id) = 8 := by
    rw [card_biUnion hG_pd]
    calc ∑ g ∈ G_edges, #g = ∑ _g ∈ G_edges, 2 := sum_congr rfl fun g hg ↦ hG_two g hg
      _ = 8 := by simp [hG_card]
  have hWR_sub_WG : R_edges.biUnion id ⊆ G_edges.biUnion id := by
    refine biUnion_subset.mpr fun r hr ↦ ?_
    obtain ⟨b₀, hb₀, hinter⟩ := exists_inter_three_of_four_four_three hlin h2p2 haS hbS hcS
      hab hac hbc hR_sub hR_card hG_sub hG_card hB_sub hB_card hr
    exact subset_union_left.trans (cherry_subset_biUnion_of_card_four hlin h2p2 haS hcS hbS
      hac hab hbc.symm (hR_sub hr) (hB_sub hb₀) hinter hG_sub hG_card)
  have hWG_eq : G_edges.biUnion id = R_edges.biUnion id :=
    (eq_of_subset_of_card_le hWR_sub_WG (by rw [hWR_card, hWG_card])).symm
  have hno_c4 : ∀ r₁ ∈ R_edges, ∀ r₂ ∈ R_edges, r₁ ≠ r₂ →
      ∀ g₁ ∈ G_edges, ∀ g₂ ∈ G_edges, g₁ ≠ g₂ → ¬ (g₁ ∪ g₂ ⊆ r₁ ∪ r₂) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂ g₁ hg₁ g₂ hg₂ hg₁₂ hsub
    have hsub_er : (R_edges.erase r₁).erase r₂ ⊆
        R_edges.filter (fun r ↦ Disjoint (g₁ ∪ g₂) r) := by
      intro r hr
      rcases mem_erase.mp hr with ⟨hr_ne₂, hr_er₁⟩
      rcases mem_erase.mp hr_er₁ with ⟨hr_ne₁, hrR⟩
      exact mem_filter.mpr ⟨hrR, (disjoint_union_left.mpr
        ⟨hR_pd hr₁ hrR hr_ne₁.symm, hR_pd hr₂ hrR hr_ne₂.symm⟩).mono_left hsub⟩
    have hcard2 : 2 ≤ #(R_edges.filter fun r ↦ Disjoint (g₁ ∪ g₂) r) := by
      have her2 : #((R_edges.erase r₁).erase r₂) = 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hr₁₂.symm, hr₂⟩),
          card_erase_of_mem hr₁, hR_card]
      exact her2 ▸ card_le_card hsub_er
    have hle1 := card_disjoint_le_one_of_two_linkEdges hlin h2p2 hbS haS hab.symm
      (hG_sub hg₁) (hG_sub hg₂) hg₁₂ hR_sub
    omega
  obtain ⟨cyc, hmap_W, hR_eq, hG_eq⟩ := exists_cycle8_of_two_matchings hR_card hR_two hR_pd rfl
    hG_card hG_two hG_pd hWG_eq hRG_disj hno_c4
  refine ⟨cyc, fun i ↦ ?_, hR_eq, hG_eq, fun f hf ↦ ⟨?_, ?_⟩⟩
  · have hiW : cyc i ∈ R_edges.biUnion id := hmap_W ▸ mem_map_of_mem cyc (mem_univ i)
    rcases mem_biUnion.mp hiW with ⟨r, hr, hir⟩
    exact disjoint_left.mp (mem_linkEdgesOf_iff.mp (hR_sub hr)).2.2.1 hir
  · obtain ⟨g, hg, hinter⟩ := exists_inter_of_card_four hlin h2p2 hcS hbS hbc.symm
      hB_sub (by omega) hG_sub hG_card hf
    rw [hmap_W]
    exact subset_union_left.trans (cherry_subset_biUnion_of_card_four hlin h2p2 hcS hbS haS
      hbc.symm hac.symm hab.symm (hB_sub hf) (hG_sub hg) hinter hR_sub hR_card)
  · rw [mem_union]
    rintro (hfR | hfG)
    · exact disjoint_left.mp hBR_disj hf hfR
    · exact disjoint_left.mp hBG_disj hf hfG

/-! ### 4. Exclusion of Edge Degree Triple `(5, 5, 4)` -/

private def redEdgeFin8 : Fin 4 → Finset (Fin 8)
  | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5} | 3 => {6, 7}

private def greenEdgeFin8 : Fin 4 → Finset (Fin 8)
  | 0 => {1, 2} | 1 => {3, 4} | 2 => {5, 6} | 3 => {7, 0}

private def dist2ChordFin8 : Fin 8 → Finset (Fin 8)
  | 0 => {0, 2} | 1 => {1, 3} | 2 => {2, 4} | 3 => {3, 5}
  | 4 => {4, 6} | 5 => {5, 7} | 6 => {6, 0} | 7 => {7, 1}

private def len3ChordFin8 : Fin 8 → Finset (Fin 8)
  | 0 => {0, 3} | 1 => {1, 4} | 2 => {2, 5} | 3 => {3, 6}
  | 4 => {4, 7} | 5 => {5, 0} | 6 => {6, 1} | 7 => {7, 2}

private def len4ChordFin8 : Fin 4 → Finset (Fin 8)
  | 0 => {0, 4} | 1 => {1, 5} | 2 => {2, 6} | 3 => {3, 7}

private def validChordFin8 (k : Fin 12) : Finset (Fin 8) :=
  if hk : k.1 < 8 then len3ChordFin8 ⟨k.1, hk⟩ else len4ChordFin8 ⟨k.1 - 8, by omega⟩

private def cycleEdgesFin8 : Finset (Finset (Fin 8)) :=
  {{0, 1}, {2, 3}, {4, 5}, {6, 7}, {1, 2}, {3, 4}, {5, 6}, {7, 0}}

private def badSingleChord (p : Finset (Fin 8)) : Prop :=
  (∃ r g₁ g₂ : Fin 4, g₁ ≠ g₂ ∧ (p ∩ redEdgeFin8 r).Nonempty ∧
      Disjoint (p ∪ redEdgeFin8 r) (greenEdgeFin8 g₁ ∪ greenEdgeFin8 g₂)) ∨
    (∃ g r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧ (p ∩ greenEdgeFin8 g).Nonempty ∧
      Disjoint (p ∪ greenEdgeFin8 g) (redEdgeFin8 r₁ ∪ redEdgeFin8 r₂))

private def badChordPair (q₁ q₂ : Finset (Fin 8)) : Prop :=
  (∃ r₁ r₂ : Fin 4, r₁ ≠ r₂ ∧ Disjoint (q₁ ∪ q₂) (redEdgeFin8 r₁ ∪ redEdgeFin8 r₂)) ∨
    (∃ g₁ g₂ : Fin 4, g₁ ≠ g₂ ∧ Disjoint (q₁ ∪ q₂) (greenEdgeFin8 g₁ ∪ greenEdgeFin8 g₂)) ∨
    (∃ r g : Fin 4, (redEdgeFin8 r ∩ greenEdgeFin8 g).Nonempty ∧
      Disjoint (redEdgeFin8 r ∪ greenEdgeFin8 g) (q₁ ∪ q₂))

private instance instDecidableBadChordPair (q₁ q₂ : Finset (Fin 8)) :
    Decidable (badChordPair q₁ q₂) := by
  unfold badChordPair; infer_instance

private lemma pair_fin8_classify {x y : Fin 8} (hxy : x ≠ y) :
    ({x, y} : Finset (Fin 8)) ∈ cycleEdgesFin8 ∨
      (∃ i : Fin 8, {x, y} = dist2ChordFin8 i) ∨
      (∃ i : Fin 8, {x, y} = len3ChordFin8 i) ∨
      (∃ i : Fin 4, {x, y} = len4ChordFin8 i) := by
  revert x y hxy; decide

private lemma badSingleChord_dist2 (i : Fin 8) : badSingleChord (dist2ChordFin8 i) := by
  fin_cases i
  · exact Or.inl ⟨0, 1, 2, by decide⟩
  · exact Or.inr ⟨0, 2, 3, by decide⟩
  · exact Or.inl ⟨1, 2, 3, by decide⟩
  · exact Or.inr ⟨1, 3, 0, by decide⟩
  · exact Or.inl ⟨2, 3, 0, by decide⟩
  · exact Or.inr ⟨2, 0, 1, by decide⟩
  · exact Or.inl ⟨3, 0, 1, by decide⟩
  · exact Or.inr ⟨3, 1, 2, by decide⟩

private lemma len3_pair_case4 (i j : Fin 8) (hd : Disjoint (len3ChordFin8 i) (len3ChordFin8 j))
    (hgood : ¬ badChordPair (len3ChordFin8 i) (len3ChordFin8 j)) :
    (i - j : Fin 8) = 2 ∨ (j - i : Fin 8) = 2 := by
  fin_cases i <;> (revert j hd hgood; decide)

private lemma case4_no_third (i j : Fin 8) (hstep : (i - j : Fin 8) = 2 ∨ (j - i : Fin 8) = 2)
    (k : Fin 12) (hd₁ : Disjoint (len3ChordFin8 i) (validChordFin8 k))
    (hd₂ : Disjoint (len3ChordFin8 j) (validChordFin8 k)) :
    badChordPair (len3ChordFin8 i) (validChordFin8 k) ∨
      badChordPair (len3ChordFin8 j) (validChordFin8 k) := by
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hstep; decide) | (revert k hd₁ hd₂; decide)

private lemma len4_pair_case6 (i j : Fin 4) (hd : Disjoint (len4ChordFin8 i) (len4ChordFin8 j))
    (hgood : ¬ badChordPair (len4ChordFin8 i) (len4ChordFin8 j)) :
    (i - j : Fin 4) = 2 := by
  fin_cases i <;> (revert j hd hgood; decide)

private lemma case6_no_third (i j : Fin 4) (hstep : (i - j : Fin 4) = 2)
    (k : Fin 12) (hd₁ : Disjoint (len4ChordFin8 i) (validChordFin8 k))
    (hd₂ : Disjoint (len4ChordFin8 j) (validChordFin8 k)) :
    badChordPair (len4ChordFin8 i) (validChordFin8 k) ∨
      badChordPair (len4ChordFin8 j) (validChordFin8 k) := by
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hstep; decide) | (revert k hd₁ hd₂; decide)

private lemma no_three_blue_chords_fin8 {p₀ p₁ p₂ : Finset (Fin 8)}
    (hp₀2 : #p₀ = 2) (hp₁2 : #p₁ = 2) (hp₂2 : #p₂ = 2)
    (hd₀₁ : Disjoint p₀ p₁) (hd₀₂ : Disjoint p₀ p₂) (hd₁₂ : Disjoint p₁ p₂)
    (hc₀ : p₀ ∉ cycleEdgesFin8) (hc₁ : p₁ ∉ cycleEdgesFin8) (hc₂ : p₂ ∉ cycleEdgesFin8)
    (hs₀ : ¬ badSingleChord p₀) (hs₁ : ¬ badSingleChord p₁) (hs₂ : ¬ badSingleChord p₂)
    (hp₀₁ : ¬ badChordPair p₀ p₁) (hp₀₂ : ¬ badChordPair p₀ p₂)
    (hp₁₂ : ¬ badChordPair p₁ p₂) : False := by
  have mem_34 : ∀ {p : Finset (Fin 8)}, #p = 2 → p ∉ cycleEdgesFin8 → ¬ badSingleChord p →
      (∃ i : Fin 8, p = len3ChordFin8 i) ∨ (∃ i : Fin 4, p = len4ChordFin8 i) := by
    intro p hp2 hnc hns
    rcases card_eq_two.mp hp2 with ⟨x, y, hxy, rfl⟩
    rcases pair_fin8_classify hxy with hc | ⟨i, hd2⟩ | h3 | h4
    · exact (hnc hc).elim
    · exact (hns (hd2 ▸ badSingleChord_dist2 i)).elim
    · exact Or.inl h3
    · exact Or.inr h4
  have to_valid : ∀ {p : Finset (Fin 8)},
      (∃ i : Fin 8, p = len3ChordFin8 i) ∨ (∃ i : Fin 4, p = len4ChordFin8 i) →
      ∃ k : Fin 12, p = validChordFin8 k := by
    rintro p (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i.1, by omega⟩, by simp [validChordFin8, i.2]⟩
    · refine ⟨⟨i.1 + 8, by omega⟩, ?_⟩
      have hnot : ¬ (i.1 + 8 < 8) := by omega
      simp [validChordFin8, hnot]
  have ref_len3 : ∀ {q₁ q₂ q₃ : Finset (Fin 8)},
      (∃ i : Fin 8, q₁ = len3ChordFin8 i) → (∃ j : Fin 8, q₂ = len3ChordFin8 j) →
      (∃ k : Fin 12, q₃ = validChordFin8 k) →
      Disjoint q₁ q₂ → Disjoint q₁ q₃ → Disjoint q₂ q₃ →
      ¬ badChordPair q₁ q₂ → ¬ badChordPair q₁ q₃ → ¬ badChordPair q₂ q₃ → False := by
    rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ d12 d13 d23 g12 g13 g23
    exact (case4_no_third i j (len3_pair_case4 i j d12 g12) k d13 d23).elim g13 g23
  have ref_len4 : ∀ {q₁ q₂ q₃ : Finset (Fin 8)},
      (∃ i : Fin 4, q₁ = len4ChordFin8 i) → (∃ j : Fin 4, q₂ = len4ChordFin8 j) →
      (∃ k : Fin 12, q₃ = validChordFin8 k) →
      Disjoint q₁ q₂ → Disjoint q₁ q₃ → Disjoint q₂ q₃ →
      ¬ badChordPair q₁ q₂ → ¬ badChordPair q₁ q₃ → ¬ badChordPair q₂ q₃ → False := by
    rintro _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ d12 d13 d23 g12 g13 g23
    exact (case6_no_third i j (len4_pair_case6 i j d12 g12) k d13 d23).elim g13 g23
  have bad_symm : ∀ {q₁ q₂ : Finset (Fin 8)}, ¬ badChordPair q₁ q₂ → ¬ badChordPair q₂ q₁ := by
    intro q₁ q₂ hg hb; apply hg; unfold badChordPair at hb ⊢; rw [union_comm q₁ q₂]; exact hb
  have h0 := mem_34 hp₀2 hc₀ hs₀
  have h1 := mem_34 hp₁2 hc₁ hs₁
  have h2 := mem_34 hp₂2 hc₂ hs₂
  rcases h0 with h0₃ | h0₄ <;> rcases h1 with h1₃ | h1₄ <;> rcases h2 with h2₃ | h2₄
  · exact ref_len3 h0₃ h1₃ (to_valid (Or.inl h2₃)) hd₀₁ hd₀₂ hd₁₂ hp₀₁ hp₀₂ hp₁₂
  · exact ref_len3 h0₃ h1₃ (to_valid (Or.inr h2₄)) hd₀₁ hd₀₂ hd₁₂ hp₀₁ hp₀₂ hp₁₂
  · exact ref_len3 h0₃ h2₃ (to_valid (Or.inr h1₄)) hd₀₂ hd₀₁ hd₁₂.symm hp₀₂ hp₀₁ (bad_symm hp₁₂)
  · exact ref_len4 h1₄ h2₄ (to_valid (Or.inl h0₃)) hd₁₂ hd₀₁.symm hd₀₂.symm hp₁₂
      (bad_symm hp₀₁) (bad_symm hp₀₂)
  · exact ref_len3 h1₃ h2₃ (to_valid (Or.inr h0₄)) hd₁₂ hd₀₁.symm hd₀₂.symm hp₁₂
      (bad_symm hp₀₁) (bad_symm hp₀₂)
  · exact ref_len4 h0₄ h2₄ (to_valid (Or.inl h1₃)) hd₀₂ hd₀₁ hd₁₂.symm hp₀₂ hp₀₁ (bad_symm hp₁₂)
  · exact ref_len4 h0₄ h1₄ (to_valid (Or.inl h2₃)) hd₀₁ hd₀₂ hd₁₂ hp₀₁ hp₀₂ hp₁₂
  · exact ref_len4 h0₄ h1₄ (to_valid (Or.inr h2₄)) hd₀₁ hd₀₂ hd₁₂ hp₀₁ hp₀₂ hp₁₂

/-- In a `2 P_2`-free linear `3`-uniform hypergraph `G`, no hyperedge `e ∈ G.edges` has degree
triple dominating `(5, 5, 4)`. -/
theorem not_hasEdgeDegreeGe_five_five_four {G : UniformHypergraph 3 V} (hlin : G.IsLinear)
    (h2p2 : ¬ (disjointCopies 2 (loosePath 3 2)).Embeds G) (e : Finset V) :
    ¬ HasEdgeDegreeGe G e 5 5 4 := by
  rw [hasEdgeDegreeGe_def]
  rintro ⟨he, a, hae, b, hbe, c, hce, hab, hbc, hac, hda, hdb, hdc⟩
  have he_eq : e = {a, b, c} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [G.edge_card e he, card_insert_of_notMem (by simp [hab, hac]),
        card_insert_of_notMem (by simp [hbc]), card_singleton]
  have hcard_link : ∀ z w₁ w₂ : V, z ≠ w₁ → z ≠ w₂ → ({z, w₁, w₂} : Finset V) = {a, b, c} →
      G.degree z - 1 ≤ #(linkEdgesOf G {a, b, c} z) := by
    intro z w₁ w₂ hzw₁ hzw₂ hset
    have he_abc : ({a, b, c} : Finset V) ∈ G.edges := he_eq ▸ he
    have hz_abc : z ∈ ({a, b, c} : Finset V) := hset ▸ by simp
    have he_inc : ({a, b, c} : Finset V) ∈ G.incEdges z := mem_incEdges_iff.mpr ⟨he_abc, hz_abc⟩
    have hsub : ((G.incEdges z).erase {a, b, c}).image (·.erase z) ⊆
        linkEdgesOf G {a, b, c} z := by
      intro p hp
      rcases mem_image.mp hp with ⟨h, hh, rfl⟩
      rcases mem_erase.mp hh with ⟨hne_abc, hinc⟩
      rcases mem_incEdges_iff.mp hinc with ⟨hh_ed, hzh⟩
      refine mem_image.mpr ⟨h, mem_filter.mpr ⟨hinc, ?_⟩, rfl⟩
      rw [← hset]
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rcases mem_erase.mp hx₁ with ⟨hxz, hxh⟩
      rcases mem_insert.mp hx₂ with rfl | hrest
      · exact hxz rfl
      · rcases mem_insert.mp hrest with rfl | hlast
        · exact hne_abc (hlin.eq_of_pair_subset hh_ed he_abc hzw₁ hzh hxh hz_abc
            (hset ▸ by simp))
        · rw [mem_singleton.mp hlast] at hxh
          exact hne_abc (hlin.eq_of_pair_subset hh_ed he_abc hzw₂ hzh hxh hz_abc
            (hset ▸ by simp))
    have hinj := injOn_erase_of_subset_incEdges (erase_subset {a, b, c} (G.incEdges z))
    calc G.degree z - 1
        = #((G.incEdges z).erase {a, b, c}) := by rw [card_erase_of_mem he_inc, degree_def]
      _ = #(((G.incEdges z).erase {a, b, c}).image (·.erase z)) := (card_image_of_injOn hinj).symm
      _ ≤ #(linkEdgesOf G {a, b, c} z) := card_le_card hsub
  obtain ⟨R_edges, hR_sub, hR_card⟩ := exists_subset_card_eq
    ((by omega : 4 ≤ G.degree a - 1).trans (hcard_link a b c hab hac rfl))
  obtain ⟨G_edges, hG_sub, hG_card⟩ := exists_subset_card_eq
    ((by omega : 4 ≤ G.degree b - 1).trans
      (hcard_link b a c hab.symm hbc (by ext x; simp; tauto)))
  obtain ⟨B_edges, hB_sub, hB_card⟩ := exists_subset_card_eq
    ((by omega : 3 ≤ G.degree c - 1).trans
      (hcard_link c a b hac.symm hbc.symm (by ext x; simp; tauto)))
  obtain ⟨cyc, _, hR_eq, hG_eq, hB_chords⟩ := redGreen_cycle8_and_blue_chords hlin h2p2
    hab hbc hac hR_sub hR_card hG_sub hG_card hB_sub hB_card
  have hB_pd := (pairwiseDisjoint_linkEdgesOf hlin {a, b, c} c).subset hB_sub
  obtain ⟨f₀, B₁, hf₀_not, hB_eq₀, hB₁_card⟩ := card_eq_succ.mp hB_card
  obtain ⟨f₁, B₂, hf₁_not, hB₁_eq, hB₂_card⟩ := card_eq_succ.mp hB₁_card
  obtain ⟨f₂, hB₂_eq⟩ := card_eq_one.mp hB₂_card
  have hB_eq : B_edges = insert f₀ (insert f₁ {f₂}) := by rw [← hB_eq₀, ← hB₁_eq, hB₂_eq]
  have hf₀B : f₀ ∈ B_edges := hB_eq ▸ by simp
  have hf₁B : f₁ ∈ B_edges := hB_eq ▸ by simp
  have hf₂B : f₂ ∈ B_edges := hB_eq ▸ by simp
  have hf₀₁ : f₀ ≠ f₁ := fun h ↦ hf₀_not (hB₁_eq ▸ h ▸ by simp)
  have hf₀₂ : f₀ ≠ f₂ := fun h ↦ hf₀_not (hB₁_eq ▸ hB₂_eq ▸ h ▸ by simp)
  have hf₁₂ : f₁ ≠ f₂ := fun h ↦ hf₁_not (hB₂_eq ▸ h ▸ by simp)
  let pull (f : Finset V) : Finset (Fin 8) := univ.filter fun i ↦ cyc i ∈ f
  have map_pull : ∀ f ∈ B_edges, (pull f).map cyc = f := by
    intro f hf; ext v
    simp only [pull, mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hv ↦ ?_⟩
    rcases mem_map.mp ((hB_chords f hf).1 hv) with ⟨i, _, rfl⟩
    exact ⟨i, hv, rfl⟩
  have map_disj : ∀ {X Y : Finset (Fin 8)}, Disjoint X Y → Disjoint (X.map cyc) (Y.map cyc) := by
    intro X Y hd
    refine disjoint_left.mpr fun _ hx hy ↦ ?_
    rcases mem_map.mp hx with ⟨i, hi, rfl⟩
    rcases mem_map.mp hy with ⟨j, hj, hij⟩
    exact disjoint_left.mp hd hi (cyc.injective hij ▸ hj)
  have map_ne : ∀ {X Y : Finset (Fin 8)}, X ≠ Y → X.map cyc ≠ Y.map cyc := by
    intro X Y hne hEq; apply hne; ext i; constructor
    · intro hi; have hm := mem_map_of_mem cyc hi; rw [hEq] at hm; simpa using hm
    · intro hi; have hm := mem_map_of_mem cyc hi; rw [← hEq] at hm; simpa using hm
  have hred_mem : ∀ r : Fin 4, (redEdgeFin8 r).map cyc ∈ R_edges := by
    intro r; rw [hR_eq]; fin_cases r <;> simp [redEdgeFin8]
  have hgreen_mem : ∀ g : Fin 4, (greenEdgeFin8 g).map cyc ∈ G_edges := by
    intro g; rw [hG_eq]; fin_cases g <;> simp [greenEdgeFin8]
  have hred_ne : ∀ {r₁ r₂ : Fin 4}, r₁ ≠ r₂ →
      (redEdgeFin8 r₁).map cyc ≠ (redEdgeFin8 r₂).map cyc := by
    intro r₁ r₂ hr
    exact map_ne fun hEq ↦ (by revert r₁ r₂ hr hEq; decide)
  have hgreen_ne : ∀ {g₁ g₂ : Fin 4}, g₁ ≠ g₂ →
      (greenEdgeFin8 g₁).map cyc ≠ (greenEdgeFin8 g₂).map cyc := by
    intro g₁ g₂ hg
    exact map_ne fun hEq ↦ (by revert g₁ g₂ hg hEq; decide)
  have pull_not_cycle : ∀ f ∈ B_edges, pull f ∉ cycleEdgesFin8 := by
    intro f hf hmem
    apply (hB_chords f hf).2
    rw [← map_pull f hf, hR_eq, hG_eq]
    simp only [cycleEdgesFin8, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;> (rw [h]; simp)
  have pull_not_badSingle : ∀ f ∈ B_edges, ¬ badSingleChord (pull f) := by
    intro f hf hbad
    rcases hbad with ⟨r, g₁, g₂, hg₁₂, hinter, hdisj⟩ | ⟨g, r₁, r₂, hr₁₂, hinter, hdisj⟩
    · have hinterV : (f ∩ (redEdgeFin8 r).map cyc).Nonempty := by
        rw [← map_pull f hf, ← map_inter]; exact hinter.map
      exact two_disjoint_false
        (card_disjoint_le_one_of_cherry hlin h2p2 (by simp) (by simp) (by simp)
          hac.symm hbc.symm hab (hB_sub hf) (hR_sub (hred_mem r)) hinterV hG_sub)
        (hgreen_mem g₁) (hgreen_mem g₂) (hgreen_ne hg₁₂)
        (by rw [← map_pull f hf, ← map_union]; exact map_disj (hdisj.mono_right subset_union_left))
        (by rw [← map_pull f hf, ← map_union]; exact map_disj (hdisj.mono_right subset_union_right))
    · have hinterV : (f ∩ (greenEdgeFin8 g).map cyc).Nonempty := by
        rw [← map_pull f hf, ← map_inter]; exact hinter.map
      exact two_disjoint_false
        (card_disjoint_le_one_of_cherry hlin h2p2 (by simp) (by simp) (by simp)
          hbc.symm hac.symm hab.symm (hB_sub hf) (hG_sub (hgreen_mem g)) hinterV hR_sub)
        (hred_mem r₁) (hred_mem r₂) (hred_ne hr₁₂)
        (by rw [← map_pull f hf, ← map_union]; exact map_disj (hdisj.mono_right subset_union_left))
        (by rw [← map_pull f hf, ← map_union]; exact map_disj (hdisj.mono_right subset_union_right))
  have pull_not_badPair : ∀ f ∈ B_edges, ∀ f' ∈ B_edges, f ≠ f' →
      ¬ badChordPair (pull f) (pull f') := by
    intro f hf f' hf' hff' hbad
    rcases hbad with ⟨r₁, r₂, hr₁₂, hdisj⟩ | ⟨g₁, g₂, hg₁₂, hdisj⟩ | ⟨r, g, hinter, hdisj⟩
    · exact two_disjoint_false
        (card_disjoint_le_one_of_two_linkEdges hlin h2p2 (by simp) (by simp) hac.symm
          (hB_sub hf) (hB_sub hf') hff' hR_sub)
        (hred_mem r₁) (hred_mem r₂) (hred_ne hr₁₂)
        (by rw [← map_pull f hf, ← map_pull f' hf', ← map_union]
            exact map_disj (hdisj.mono_right subset_union_left))
        (by rw [← map_pull f hf, ← map_pull f' hf', ← map_union]
            exact map_disj (hdisj.mono_right subset_union_right))
    · exact two_disjoint_false
        (card_disjoint_le_one_of_two_linkEdges hlin h2p2 (by simp) (by simp) hbc.symm
          (hB_sub hf) (hB_sub hf') hff' hG_sub)
        (hgreen_mem g₁) (hgreen_mem g₂) (hgreen_ne hg₁₂)
        (by rw [← map_pull f hf, ← map_pull f' hf', ← map_union]
            exact map_disj (hdisj.mono_right subset_union_left))
        (by rw [← map_pull f hf, ← map_pull f' hf', ← map_union]
            exact map_disj (hdisj.mono_right subset_union_right))
    · have hinterV : ((redEdgeFin8 r).map cyc ∩ (greenEdgeFin8 g).map cyc).Nonempty := by
        rw [← map_inter]; exact hinter.map
      exact two_disjoint_false
        (card_disjoint_le_one_of_cherry hlin h2p2 (by simp) (by simp) (by simp)
          hab hac hbc (hR_sub (hred_mem r)) (hG_sub (hgreen_mem g)) hinterV hB_sub)
        hf hf' hff'
        (by rw [← map_pull f hf, ← map_union]; exact map_disj (hdisj.mono_right subset_union_left))
        (by rw [← map_pull f' hf', ← map_union]
            exact map_disj (hdisj.mono_right subset_union_right))
  have pull_card : ∀ f ∈ B_edges, #(pull f) = 2 := fun f hf ↦ by
    rw [← card_map cyc, map_pull f hf]
    exact (mem_linkEdgesOf_iff.mp (hB_sub hf)).1
  have pull_disj : ∀ f ∈ B_edges, ∀ f' ∈ B_edges, f ≠ f' → Disjoint (pull f) (pull f') :=
    fun f hf f' hf' hff' ↦ disjoint_left.mpr fun i hi hi' ↦
      disjoint_left.mp (hB_pd hf hf' hff') ((mem_filter.mp hi).2) ((mem_filter.mp hi').2)
  exact no_three_blue_chords_fin8
    (pull_card f₀ hf₀B) (pull_card f₁ hf₁B) (pull_card f₂ hf₂B)
    (pull_disj f₀ hf₀B f₁ hf₁B hf₀₁) (pull_disj f₀ hf₀B f₂ hf₂B hf₀₂)
    (pull_disj f₁ hf₁B f₂ hf₂B hf₁₂)
    (pull_not_cycle f₀ hf₀B) (pull_not_cycle f₁ hf₁B) (pull_not_cycle f₂ hf₂B)
    (pull_not_badSingle f₀ hf₀B) (pull_not_badSingle f₁ hf₁B) (pull_not_badSingle f₂ hf₂B)
    (pull_not_badPair f₀ hf₀B f₁ hf₁B hf₀₁) (pull_not_badPair f₀ hf₀B f₂ hf₂B hf₀₂)
    (pull_not_badPair f₁ hf₁B f₂ hf₂B hf₁₂)

end LinkHelpers

end Papers.arxiv_2601_19068
