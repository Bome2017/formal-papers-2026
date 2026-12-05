module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Chen, Jialin He, Tianying Xie,
   "Saturation numbers for $3$-uniform Berge-$K_4$", arXiv:2601.18455,
   https://arxiv.org/abs/2601.18455. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18455.Defs

/-!
# Vertex Neighborhoods, Pair Neighborhoods, and Link Pairs for $3$-Graphs

This module defines open vertex neighborhoods $N_{\mathcal{H}}(v)$, pair neighborhoods
$N_{\mathcal{H}}(u, v)$, and unordered link pairs $N^d_{\mathcal{H}}(v)$ for $3$-uniform
hypergraphs (`arXiv:2601.18455v1`, Section 1.1), together with degree, codegree, and isomorphism
preservation lemmas under standard Lean axioms.

## Main declarations

- **Vertex neighborhoods**: `Papers.arxiv_2601_18455.incNeighbors`,
  `Papers.arxiv_2601_18455.mem_incNeighbors_iff`,
  `Papers.arxiv_2601_18455.card_incNeighbors_le_two_mul_degree`,
  `Papers.arxiv_2601_18455.mem_incNeighbors_iso_iff`,
  `Papers.arxiv_2601_18455.card_incNeighbors_iso_eq`.
- **Pair neighborhoods & codegree**: `Papers.arxiv_2601_18455.pairNeighbors`,
  `Papers.arxiv_2601_18455.mem_pairNeighbors_iff`,
  `Papers.arxiv_2601_18455.card_pairNeighbors_eq_codegree`.
- **Link pairs**: `Papers.arxiv_2601_18455.linkPairs`,
  `Papers.arxiv_2601_18455.mem_linkPairs_iff`,
  `Papers.arxiv_2601_18455.card_linkPairs_eq_degree`.

## Source correspondence

- `saturation_numbers_for_Berge_K4-260126.tex`, Section 1.1 (Definitions and notations):
  $N_{\mathcal{H}}(v)$, $N_{\mathcal{H}}(u, v)$, $d_{\mathcal{H}}(u, v)$, and
  $N^d_{\mathcal{H}}(v)$.
-/

public section

namespace Papers.arxiv_2601_18455

open Finset TauCeti TauCeti.UniformHypergraph

section Neighborhoods

variable {V V' : Type*} [DecidableEq V]

/-- The open neighborhood $N_{\mathcal{H}}(v)$ of `v` in `H`: vertices `w ≠ v` sharing a
hyperedge with `v`. -/
def incNeighbors (H : UniformHypergraph 3 V) (v : V) : Finset V :=
  (H.incEdges v).biUnion (·.erase v)

/-- Definitional unfolding of `incNeighbors H v`. -/
lemma incNeighbors_def (H : UniformHypergraph 3 V) (v : V) :
    incNeighbors H v = (H.incEdges v).biUnion (·.erase v) := by rfl

/-- Membership characterization of `incNeighbors H v`. -/
@[simp, grind =] lemma mem_incNeighbors_iff {H : UniformHypergraph 3 V} {v w : V} :
    w ∈ incNeighbors H v ↔ w ≠ v ∧ ∃ e ∈ H.edges, v ∈ e ∧ w ∈ e := by
  simp only [incNeighbors_def, mem_biUnion, mem_erase, mem_incEdges_iff]
  exact ⟨fun ⟨e, ⟨he, hve⟩, hwv, hwe⟩ ↦ ⟨hwv, e, he, hve, hwe⟩,
    fun ⟨hwv, e, he, hve, hwe⟩ ↦ ⟨e, ⟨he, hve⟩, hwv, hwe⟩⟩

/-- No vertex belongs to its own neighborhood `incNeighbors H v`. -/
lemma notMem_incNeighbors_self (H : UniformHypergraph 3 V) (v : V) :
    v ∉ incNeighbors H v := by
  simp

/-- Symmetry of membership in `incNeighbors`. -/
lemma mem_incNeighbors_comm {H : UniformHypergraph 3 V} {u v : V} :
    u ∈ incNeighbors H v ↔ v ∈ incNeighbors H u := by
  simp only [mem_incNeighbors_iff, ne_comm]
  exact and_congr Iff.rfl (exists_congr fun _ ↦ and_congr Iff.rfl and_comm)

/-- If `v` has a neighbor `w ∈ incNeighbors H v`, then `0 < H.degree v`. -/
lemma degree_pos_of_mem_incNeighbors {H : UniformHypergraph 3 V} {v w : V}
    (hw : w ∈ incNeighbors H v) : 0 < H.degree v := by
  rcases mem_incNeighbors_iff.mp hw with ⟨_, e, he, hve, _⟩
  rw [degree_def]
  exact card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hve⟩⟩

/-- Every vertex in a `3`-graph has at most `2 * H.degree v` neighbors. -/
theorem card_incNeighbors_le_two_mul_degree (H : UniformHypergraph 3 V) (v : V) :
    #(incNeighbors H v) ≤ 2 * H.degree v := by
  rw [incNeighbors_def, degree_def]
  refine (card_biUnion_le).trans ?_
  have hle : ∀ e ∈ H.incEdges v, #(e.erase v) ≤ 2 := fun e he ↦ by
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    rw [card_erase_of_mem hve, H.edge_card e heH]
  exact (sum_le_sum hle).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])

/-- Hypergraph isomorphisms preserve `incNeighbors`. -/
theorem mem_incNeighbors_iso_iff [DecidableEq V'] {H₁ : UniformHypergraph 3 V}
    {H₂ : UniformHypergraph 3 V'} (eH : H₁.Iso H₂) {v w : V} :
    eH w ∈ incNeighbors H₂ (eH v) ↔ w ∈ incNeighbors H₁ v := by
  simp only [mem_incNeighbors_iff]
  refine and_congr (EquivLike.injective eH).ne_iff ⟨?_, ?_⟩
  · rintro ⟨e, he, hve, hwe⟩
    refine ⟨e.map eH.symm.toEquiv.toEmbedding, eH.symm.map_mem_edges_iff.mpr he, ?_, ?_⟩
    · exact mem_map.mpr ⟨eH v, hve, by
        dsimp; rw [Iso.symm_toEquiv, ← Iso.coe_toEquiv eH, Equiv.symm_apply_apply]⟩
    · exact mem_map.mpr ⟨eH w, hwe, by
        dsimp; rw [Iso.symm_toEquiv, ← Iso.coe_toEquiv eH, Equiv.symm_apply_apply]⟩
  · rintro ⟨e, he, hve, hwe⟩
    refine ⟨e.map eH.toEquiv.toEmbedding, eH.map_mem_edges_iff.mpr he, ?_, ?_⟩
    · exact mem_map.mpr ⟨v, hve, rfl⟩
    · exact mem_map.mpr ⟨w, hwe, rfl⟩

/-- Hypergraph isomorphisms preserve neighborhood cardinalities. -/
theorem card_incNeighbors_iso_eq [DecidableEq V'] {H₁ : UniformHypergraph 3 V}
    {H₂ : UniformHypergraph 3 V'} (eH : H₁.Iso H₂) (v : V) :
    #(incNeighbors H₂ (eH v)) = #(incNeighbors H₁ v) := by
  refine card_bij (fun w _ ↦ eH.symm w) ?_ ?_ ?_
  · intro w hw
    have hinv : eH (eH.symm w) = w := by
      rw [← Iso.coe_toEquiv eH, ← Iso.coe_toEquiv eH.symm, Iso.symm_toEquiv,
        Equiv.apply_symm_apply]
    exact (mem_incNeighbors_iso_iff eH).mp (hinv.symm ▸ hw)
  · intro _ _ _ _ hEq
    exact eH.symm.injective hEq
  · intro u hu
    refine ⟨eH u, (mem_incNeighbors_iso_iff eH).mpr hu, ?_⟩
    rw [← Iso.coe_toEquiv eH.symm, Iso.symm_toEquiv, ← Iso.coe_toEquiv eH,
      Equiv.symm_apply_apply]

/-- The pair neighborhood $N_{\mathcal{H}}(u, v) = \{w : uvw \in E(\mathcal{H})\}$ for distinct
vertices `u ≠ v` (empty when `u = v`). -/
def pairNeighbors (H : UniformHypergraph 3 V) (u v : V) : Finset V :=
  if u = v then ∅ else (H.edges.filter ({u, v} ⊆ ·)).biUnion (· \ {u, v})

/-- Definitional unfolding of `pairNeighbors H u v`. -/
lemma pairNeighbors_def (H : UniformHypergraph 3 V) (u v : V) :
    pairNeighbors H u v =
      if u = v then ∅ else (H.edges.filter ({u, v} ⊆ ·)).biUnion (· \ {u, v}) := by rfl

/-- Membership characterization of `pairNeighbors H u v`. -/
@[simp, grind =] lemma mem_pairNeighbors_iff {H : UniformHypergraph 3 V} {u v w : V} :
    w ∈ pairNeighbors H u v ↔ u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ {u, v, w} ∈ H.edges := by
  rw [pairNeighbors_def]
  split_ifs with huv
  · subst huv; simp
  · simp only [mem_biUnion, mem_filter, mem_sdiff, mem_insert, mem_singleton, not_or]
    constructor
    · rintro ⟨e, ⟨he, hsub⟩, hwe, hwu, hwv⟩
      refine ⟨huv, hwu, hwv, ?_⟩
      have hsub3 : {u, v, w} ⊆ e := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hwe
      have hwu' : u ≠ w := fun h ↦ hwu h.symm
      have hwv' : v ≠ w := fun h ↦ hwv h.symm
      have hcard3 : #({u, v, w} : Finset V) = 3 := by
        rw [card_insert_of_notMem (by simp [huv, hwu']), card_pair hwv']
      have hEq : {u, v, w} = e := eq_of_subset_of_card_le hsub3 (by rw [H.edge_card e he, hcard3])
      rwa [hEq]
    · rintro ⟨_, hwu, hwv, hmem⟩
      exact ⟨{u, v, w}, ⟨hmem, fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz; aesop⟩,
        by simp, hwu, hwv⟩

/-- `pairNeighbors H u v` is symmetric in `u` and `v`. -/
lemma pairNeighbors_comm (H : UniformHypergraph 3 V) (u v : V) :
    pairNeighbors H u v = pairNeighbors H v u := by
  ext w
  simp only [mem_pairNeighbors_iff, ne_comm]
  rw [show ({u, v, w} : Finset V) = {v, u, w} by ext z; simp [or_left_comm]]
  tauto

/-- For distinct `u ≠ v`, `#(pairNeighbors H u v) = H.codegree {u, v}`. -/
theorem card_pairNeighbors_eq_codegree {H : UniformHypergraph 3 V} {u v : V} (huv : u ≠ v) :
    #(pairNeighbors H u v) = H.codegree {u, v} := by
  rw [codegree_def]
  refine card_bij (fun w _ ↦ {u, v, w}) ?_ ?_ ?_
  · intro w hw
    rcases mem_pairNeighbors_iff.mp hw with ⟨_, _, _, hmem⟩
    refine mem_filter.mpr ⟨hmem, fun z hz ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hz ⊢
    tauto
  · intro w₁ hw₁ w₂ _ hEq
    rcases mem_pairNeighbors_iff.mp hw₁ with ⟨_, h1u, h1v, _⟩
    have hmem : w₁ ∈ ({u, v, w₂} : Finset V) := hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact absurd rfl h1u
    · exact absurd rfl h1v
    · rfl
  · intro e he
    rcases mem_filter.mp he with ⟨heH, hsub⟩
    have hcard_sdiff : #(e \ {u, v}) = 1 := by
      rw [card_sdiff_of_subset hsub, H.edge_card e heH, card_pair huv]
    rcases card_eq_one.mp hcard_sdiff with ⟨w, hw⟩
    have hw_mem : w ∈ e \ {u, v} := hw ▸ mem_singleton_self w
    rcases mem_sdiff.mp hw_mem with ⟨hwe, hwnot⟩
    simp only [mem_insert, mem_singleton, not_or] at hwnot
    have hwu : u ≠ w := fun h ↦ hwnot.1 h.symm
    have hwv : v ≠ w := fun h ↦ hwnot.2 h.symm
    have hcard3 : #({u, v, w} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [huv, hwu]), card_pair hwv]
    have he_eq : {u, v, w} = e := by
      refine eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [H.edge_card e heH, hcard3])
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hwe
    exact ⟨w, mem_pairNeighbors_iff.mpr ⟨huv, hwnot.1, hwnot.2, he_eq.symm ▸ heH⟩, he_eq⟩

/-- Pair neighbors of `(u, v)` belong to `incNeighbors H u`. -/
lemma pairNeighbors_subset_incNeighbors_left (H : UniformHypergraph 3 V) (u v : V) :
    pairNeighbors H u v ⊆ incNeighbors H u := by
  intro w hw
  rcases mem_pairNeighbors_iff.mp hw with ⟨_, hwu, _, hmem⟩
  exact mem_incNeighbors_iff.mpr ⟨hwu, {u, v, w}, hmem, by simp, by simp⟩

/-- Pair neighbors of `(u, v)` belong to `incNeighbors H v`. -/
lemma pairNeighbors_subset_incNeighbors_right (H : UniformHypergraph 3 V) (u v : V) :
    pairNeighbors H u v ⊆ incNeighbors H v := by
  rw [pairNeighbors_comm]
  exact pairNeighbors_subset_incNeighbors_left H v u

/-- The link pairs $N^d_{\mathcal{H}}(v)$ of `v` in `H` as unordered pairs `s(x, y)` such that
`{v, x, y} ∈ H.edges`. -/
def linkPairs (H : UniformHypergraph 3 V) (v : V) : Finset (Sym2 V) :=
  (H.incEdges v).biUnion (fun e ↦ (e.erase v).sym2.filter (fun p ↦ ¬ p.IsDiag))

/-- Definitional unfolding of `linkPairs H v`. -/
lemma linkPairs_def (H : UniformHypergraph 3 V) (v : V) :
    linkPairs H v =
      (H.incEdges v).biUnion (fun e ↦ (e.erase v).sym2.filter (fun p ↦ ¬ p.IsDiag)) := by rfl

/-- Membership characterization of `linkPairs H v`. -/
@[simp, grind =] lemma mem_linkPairs_iff {H : UniformHypergraph 3 V} {v x y : V} :
    s(x, y) ∈ linkPairs H v ↔ x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ {v, x, y} ∈ H.edges := by
  simp only [linkPairs_def, mem_biUnion, mem_filter, mem_sym2_iff, Sym2.mk_isDiag_iff,
    mem_erase, mem_incEdges_iff]
  constructor
  · rintro ⟨e, ⟨he, hve⟩, hsym, hne⟩
    have hx := hsym x (Sym2.mem_mk_left x y)
    have hy := hsym y (Sym2.mem_mk_right x y)
    have hcard3 : #({v, x, y} : Finset V) = 3 := by
      rw [card_insert_of_notMem (by simp [hx.1.symm, hy.1.symm]), card_pair hne]
    have hEq : {v, x, y} = e := eq_of_subset_of_card_le (fun z hz ↦ by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> (first | exact hve | exact hx.2 | exact hy.2))
      (by rw [H.edge_card e he, hcard3])
    exact ⟨hne, hx.1, hy.1, hEq.symm ▸ he⟩
  · rintro ⟨hxy, hxv, hyv, hmem⟩
    refine ⟨{v, x, y}, ⟨hmem, by simp⟩, fun z hz ↦ ?_, hxy⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ⟨hxv, by simp⟩
    · exact ⟨hyv, by simp⟩

/-- The number of link pairs in `linkPairs H v` equals `H.degree v`. -/
theorem card_linkPairs_eq_degree (H : UniformHypergraph 3 V) (v : V) :
    #(linkPairs H v) = H.degree v := by
  rw [degree_def]
  refine card_bij (fun p _ ↦ insert v p.toFinset) ?_ ?_ ?_
  · intro p hp
    rcases Quot.exists_rep p with ⟨⟨x, y⟩, rfl⟩
    rcases mem_linkPairs_iff.mp hp with ⟨_, _, _, hmem⟩
    have hpf : insert v (s(x, y) : Sym2 V).toFinset = {v, x, y} := by
      ext z; simp [Sym2.mem_toFinset]
    rw [hpf]
    exact mem_incEdges_iff.mpr ⟨hmem, by simp⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases Quot.exists_rep p₁ with ⟨⟨x₁, y₁⟩, rfl⟩
    rcases Quot.exists_rep p₂ with ⟨⟨x₂, y₂⟩, rfl⟩
    rcases mem_linkPairs_iff.mp hp₁ with ⟨_, h1x, h1y, _⟩
    rcases mem_linkPairs_iff.mp hp₂ with ⟨_, h2x, h2y, _⟩
    have h1 : (insert v (s(x₁, y₁) : Sym2 V).toFinset).erase v = {x₁, y₁} := by
      ext z; simp [Sym2.mem_toFinset]; grind
    have h2 : (insert v (s(x₂, y₂) : Sym2 V).toFinset).erase v = {x₂, y₂} := by
      ext z; simp [Sym2.mem_toFinset]; grind
    have hset : ({x₁, y₁} : Finset V) = {x₂, y₂} := by
      rw [← h1, ← h2, hEq]
    ext z
    have hz : z ∈ ({x₁, y₁} : Finset V) ↔ z ∈ ({x₂, y₂} : Finset V) := by rw [hset]
    simpa [Sym2.mem_iff] using hz
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heH, hve⟩
    have hcard2 : #(e.erase v) = 2 := by rw [card_erase_of_mem hve, H.edge_card e heH]
    rcases card_eq_two.mp hcard2 with ⟨x, y, hxy, hEq⟩
    have hx : x ∈ e.erase v := hEq ▸ by simp
    have hy : y ∈ e.erase v := hEq ▸ by simp
    have hxv : x ≠ v := (mem_erase.mp hx).1
    have hyv : y ≠ v := (mem_erase.mp hy).1
    have he3 : {v, x, y} = e := by
      rw [← insert_erase hve, hEq]
    refine ⟨s(x, y), mem_linkPairs_iff.mpr ⟨hxy, hxv, hyv, he3.symm ▸ heH⟩, ?_⟩
    ext z
    simp only [mem_insert, Sym2.mem_toFinset, Sym2.mem_iff]
    rw [← he3]
    simp

end Neighborhoods

end Papers.arxiv_2601_18455
