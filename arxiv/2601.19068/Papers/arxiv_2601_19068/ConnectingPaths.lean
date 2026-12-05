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

public import Papers.arxiv_2601_19068.CenterClassification

/-!
# Subset-Connecting Paths and Edges in `P_5`-Free Linear `3`-Graphs

Second part of Section 3.1 of `arXiv:2601.19068v1` (`main.tex` lines 633–657,
Lemma 3.6): structural characterization of single hyperedges and linear paths of length `k ≥ 2`
connecting two disjoint connected subhypergraphs `U, V` in a `P_5`-free linear `3`-graph `G` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19068.isKCenter_restrict_iff_induce`: equivalence of `k`-centers between
  `G.restrict S` and `G.induce S`.
- `Papers.arxiv_2601_19068.edgeConnectsSubsets_of_not_isCenter`,
  `Papers.arxiv_2601_19068.edgeConnectsSubsets_centers`,
  `Papers.arxiv_2601_19068.edgeConnectsSubsets_subhypergraph_of_not_isCenter`: single-edge
  connecting characterizations.
- `Papers.arxiv_2601_19068.connectsSubsets_length_ge_two_of_not_isCenter`,
  `Papers.arxiv_2601_19068.connectsSubsets_length_ge_two_centers`: length `k ≥ 2` connecting-path
  characterizations forcing `k = 2` and endpoint center pairs.

## Source correspondence

- `main.tex` (`arXiv:2601.19068v1`):
  - Lines 633–635 (`ConnectsSubsets`, `EdgeConnectsSubsets` in `Defs.lean`).
  - Lines 638–657 (Lemma 3.6): `edgeConnectsSubsets_of_not_isCenter`,
    `edgeConnectsSubsets_centers`, `edgeConnectsSubsets_subhypergraph_of_not_isCenter`,
    `connectsSubsets_length_ge_two_of_not_isCenter`, `connectsSubsets_length_ge_two_centers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19068

open Finset TauCeti TauCeti.UniformHypergraph

section Lemma36

variable {V : Type*}

private lemma mem_of_isLinearPathSeq_induce [DecidableEq V] {G : UniformHypergraph 3 V}
    {S : Finset V} {m : ℕ} (hm : 1 ≤ m) {w : Fin (2 * m + 1) → V}
    (hw : IsLinearPathSeq (G.induce S) m w) (i : Fin (2 * m + 1)) : w i ∈ S := by
  rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨_, hed⟩
  let j : Fin m := ⟨min (i.1 / 2) (m - 1), by omega⟩
  have hsub := (mem_induce_edges_iff.mp (hed j)).2
  rcases (by dsimp [j]; omega : i.1 = 2 * j.1 ∨ i.1 = 2 * j.1 + 1 ∨ i.1 = 2 * j.1 + 2) with
    h | h | h
  · exact hsub (by rw [show w i = w ⟨2 * j.1, by omega⟩ from congrArg w (Fin.ext h)]; simp)
  · exact hsub (by rw [show w i = w ⟨2 * j.1 + 1, by omega⟩ from congrArg w (Fin.ext h)]; simp)
  · exact hsub (by rw [show w i = w ⟨2 * j.1 + 2, by omega⟩ from congrArg w (Fin.ext h)]; simp)

/-- `k`-centers in `G.restrict S` coincide with `k`-centers in `G.induce S`. -/
theorem isKCenter_restrict_iff_induce [DecidableEq V] {G : UniformHypergraph 3 V}
    {S : Finset V} {k : ℕ} {u : V} (hu : u ∈ S) :
    IsKCenter (G.restrict S) k ⟨u, hu⟩ ↔ IsKCenter (G.induce S) k u := by
  simp only [isKCenter_iff_not_succ]
  refine ⟨fun h w hw h0 ↦ ?_, fun h w' hw' h0 ↦ ?_⟩
  · have hwS := mem_of_isLinearPathSeq_induce (by omega) hw
    rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hinj, hed⟩
    refine h (fun i ↦ ⟨w i, hwS i⟩) ((isLinearPathSeq_def _ _ _).mpr
      ⟨fun _ _ hab ↦ hinj (congrArg Subtype.val hab), fun j ↦ ?_⟩) (Subtype.ext h0)
    rw [mem_edges_restrict_iff]; simpa [map_insert] using (mem_induce_edges_iff.mp (hed j)).1
  · rcases (isLinearPathSeq_def _ _ _).mp hw' with ⟨hinj, hed⟩
    refine h (Subtype.val ∘ w') ((isLinearPathSeq_def _ _ _).mpr
      ⟨Subtype.val_injective.comp hinj, fun j ↦ mem_induce_edges_iff.mpr ⟨?_, ?_⟩⟩)
      (congrArg Subtype.val h0)
    · simpa [map_insert] using mem_edges_restrict_iff.mp (hed j)
    · intro v hv; simp only [Function.comp_apply, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact (w' _).2

/-- `1`-centers (`IsCenter`) in `G.restrict S` coincide with `1`-centers in `G.induce S`. -/
theorem isCenter_restrict_iff_induce [DecidableEq V] {G : UniformHypergraph 3 V}
    {S : Finset V} {u : V} (hu : u ∈ S) :
    IsCenter (G.restrict S) ⟨u, hu⟩ ↔ IsCenter (G.induce S) u := by
  rw [isCenter_def, isCenter_def]; exact isKCenter_restrict_iff_induce hu

private lemma subtype_map_of_subset [DecidableEq V] {S q : Finset V} (hqS : q ⊆ S) :
    (q.subtype (· ∈ S)).map (Function.Embedding.subtype _) = q := by
  ext x; simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists]
  exact ⟨fun ⟨_, _, hxq, hax⟩ ↦ hax ▸ hxq, fun hxq ↦ ⟨x, hqS hxq, hxq, rfl⟩⟩

/-- Center pairs in `G.restrict S` coincide with center pairs in `G.induce S` for `p ⊆ S`. -/
theorem isCenterPair_subtype_restrict_iff_induce [DecidableEq V] {G : UniformHypergraph 3 V}
    {S p : Finset V} (hpS : p ⊆ S) :
    IsCenterPair (G.restrict S) (p.subtype (· ∈ S)) ↔ IsCenterPair (G.induce S) p := by
  have hcard : #(p.subtype (· ∈ S)) = #p := by
    conv_rhs => rw [← subtype_map_of_subset hpS, card_map]
  simp only [isCenterPair_def, hcard]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hadj, hcov⟩ ↦ ⟨fun x hxp y hyp hxy ⟨s, hs, hxs, hys⟩ ↦ ?_,
    fun e he ↦ ?_⟩,
    fun ⟨hadj, hcov⟩ ↦ ⟨fun x hx y hy hxy ⟨s, hs, hxs, hys⟩ ↦ ?_, fun e' he' ↦ ?_⟩⟩
  · rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e, he, rfl⟩
    rcases mem_induce_edges_iff.mp he with ⟨heG, heS⟩
    have he' : e.subtype (· ∈ S) ∈ (G.restrict S).edges := by
      rw [mem_edges_restrict_iff, subtype_map_of_subset heS]; exact heG
    exact hadj ⟨x, hpS hxp⟩ (mem_subtype.mpr hxp) ⟨y, hpS hyp⟩ (mem_subtype.mpr hyp)
      (fun h ↦ hxy (congrArg Subtype.val h)) ⟨_, coe_mem_toHypergraph_edgeSet.mpr he',
        mem_coe.mpr (mem_subtype.mpr hxs), mem_coe.mpr (mem_subtype.mpr hys)⟩
  · rcases mem_induce_edges_iff.mp he with ⟨heG, heS⟩
    have he' : e.subtype (· ∈ S) ∈ (G.restrict S).edges := by
      rw [mem_edges_restrict_iff, subtype_map_of_subset heS]; exact heG
    rcases hcov _ he' with ⟨z, hz⟩
    exact ⟨z.1, mem_inter.mpr ⟨mem_subtype.mp (mem_inter.mp hz).1,
      mem_subtype.mp (mem_inter.mp hz).2⟩⟩
  · rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨e', he', rfl⟩
    have he : e'.map (Function.Embedding.subtype _) ∈ (G.induce S).edges :=
      mem_induce_edges_iff.mpr ⟨mem_edges_restrict_iff.mp he',
        fun z hz ↦ by rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩
    exact hadj x.1 (mem_subtype.mp hx) y.1 (mem_subtype.mp hy) (fun h ↦ hxy (Subtype.ext h))
      ⟨_, coe_mem_toHypergraph_edgeSet.mpr he,
        mem_coe.mpr (mem_map_of_mem _ hxs), mem_coe.mpr (mem_map_of_mem _ hys)⟩
  · have he : e'.map (Function.Embedding.subtype _) ∈ (G.induce S).edges :=
      mem_induce_edges_iff.mpr ⟨mem_edges_restrict_iff.mp he',
        fun z hz ↦ by rcases mem_map.mp hz with ⟨q, _, rfl⟩; exact q.2⟩
    rcases hcov _ he with ⟨z, hz⟩; rcases mem_inter.mp hz with ⟨hze, hzp⟩
    rcases mem_map.mp hze with ⟨q, hqe', rfl⟩; exact ⟨q, mem_inter.mpr ⟨hqe', mem_subtype.mpr hzp⟩⟩

private lemma nodup_three_lists {L₁ L₂ L₃ : List V} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) (h₃ : L₃.Nodup)
    (hd₁₂ : ∀ x ∈ L₁, ∀ y ∈ L₂, x ≠ y) (hd₁₃ : ∀ x ∈ L₁, ∀ y ∈ L₃, x ≠ y)
    (hd₂₃ : ∀ x ∈ L₂, ∀ y ∈ L₃, x ≠ y) : (L₁ ++ L₂ ++ L₃).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  exact ⟨h₁, List.nodup_append.mpr ⟨h₂, h₃, hd₂₃⟩,
    fun x hx y hy ↦ (List.mem_append.mp hy).elim (hd₁₂ x hx y) (hd₁₃ x hx y)⟩

private lemma nodup_disj_mid {U_set V_set : Finset V} (hdisj : Disjoint U_set V_set)
    {L₁ L₂ L₃ : List V} (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) (h₃ : L₃.Nodup)
    (hU : ∀ x ∈ L₁, x ∈ U_set) (hV : ∀ z ∈ L₃, z ∈ V_set)
    (hmU : ∀ y ∈ L₂, y ∉ U_set) (hmV : ∀ y ∈ L₂, y ∉ V_set) : (L₁ ++ L₂ ++ L₃).Nodup :=
  nodup_three_lists h₁ h₂ h₃ (fun _ hx _ hy h ↦ hmU _ hy (h ▸ hU _ hx))
    (fun _ hx _ hz h ↦ disjoint_left.mp hdisj (hU _ hx) (h ▸ hV _ hz))
    (fun _ hy _ hz h ↦ hmV _ hy (h ▸ hV _ hz))

private lemma nodup_reverse {L : List V} (h : L.Nodup) : L.reverse.Nodup :=
  List.nodup_reverse.mpr h

private lemma not_p5_of_list [DecidableEq V] {G : UniformHypergraph 3 V}
    (hnp5 : ¬ (loosePath 3 5).Embeds G) (L : List V) (hlen : L.length = 11) (hnd : L.Nodup)
    (he0 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ∈ G.edges)
    (he1 : ({L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} : Finset V) ∈ G.edges)
    (he2 : ({L[4]'(by omega), L[5]'(by omega), L[6]'(by omega)} : Finset V) ∈ G.edges)
    (he3 : ({L[6]'(by omega), L[7]'(by omega), L[8]'(by omega)} : Finset V) ∈ G.edges)
    (he4 : ({L[8]'(by omega), L[9]'(by omega), L[10]'(by omega)} : Finset V) ∈ G.edges) : False :=
  hnp5 <| (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
    ⟨fun i ↦ L[i.1]'(hlen ▸ i.2), (isLinearPathSeq_def G 5 _).mpr
      ⟨fun_inj_of_nodup hlen hnd, fun j ↦ by fin_cases j <;> assumption⟩⟩

private lemma exists_ext_two_of_one [DecidableEq V] {G : UniformHypergraph 3 V}
    {X : Finset V} {u : V} (hnc : ¬ IsCenter (G.induce X) u) :
    ∃ z₁ z₂ z₃ z₄ : V, ([u, z₁, z₂, z₃, z₄] : List V).Nodup ∧
      (∀ z ∈ ([z₁, z₂, z₃, z₄] : List V), z ∈ X \ {u}) ∧
      ({u, z₁, z₂} : Finset V) ∈ G.edges ∧ ({z₂, z₃, z₄} : Finset V) ∈ G.edges := by
  rw [isCenter_def, isKCenter_iff_not_succ] at hnc; push Not at hnc
  rcases hnc with ⟨w, hw, rfl⟩; have hwX := mem_of_isLinearPathSeq_induce (by decide) hw
  rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hinj, hed⟩
  refine ⟨w 1, w 2, w 3, w 4, by simpa [List.ofFn_succ] using List.nodup_ofFn.mpr hinj, ?_,
    (mem_induce_edges_iff.mp (hed 0)).1, (mem_induce_edges_iff.mp (hed 1)).1⟩
  intro z hz; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    exact mem_sdiff.mpr ⟨hwX _, mem_singleton.not.mpr (hinj.ne (by decide))⟩

private lemma exists_ext_three_of_one [DecidableEq V] {G : UniformHypergraph 3 V}
    {X : Finset V} {u : V} (hnc : ¬ IsKCenter (G.induce X) 2 u) :
    ∃ z₁ z₂ z₃ z₄ z₅ z₆ : V, ([u, z₁, z₂, z₃, z₄, z₅, z₆] : List V).Nodup ∧
      (∀ z ∈ ([z₁, z₂, z₃, z₄, z₅, z₆] : List V), z ∈ X \ {u}) ∧
      ({u, z₁, z₂} : Finset V) ∈ G.edges ∧ ({z₂, z₃, z₄} : Finset V) ∈ G.edges ∧
      ({z₄, z₅, z₆} : Finset V) ∈ G.edges := by
  rw [isKCenter_iff_not_succ] at hnc; push Not at hnc
  rcases hnc with ⟨w, hw, rfl⟩; have hwX := mem_of_isLinearPathSeq_induce (by decide) hw
  rcases (isLinearPathSeq_def _ _ _).mp hw with ⟨hinj, hed⟩
  refine ⟨w 1, w 2, w 3, w 4, w 5, w 6,
    by simpa [List.ofFn_succ] using List.nodup_ofFn.mpr hinj, ?_,
    (mem_induce_edges_iff.mp (hed 0)).1, (mem_induce_edges_iff.mp (hed 1)).1,
    (mem_induce_edges_iff.mp (hed 2)).1⟩
  intro z hz; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_sdiff.mpr ⟨hwX _, mem_singleton.not.mpr (hinj.ne (by decide))⟩

private lemma exists_ext_one_of_two [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {X g : Finset V} {a x₁ x₂ : V} (hg : g ∈ G.edges)
    (haX : a ∉ X) (hx₂ : x₂ ∈ X) (hx₁₂ : x₁ ≠ x₂) (hg_eq : g = {a, x₁, x₂})
    (hnc : ¬ IsCenter (G.induce X) x₂) :
    ∃ z₁ z₂ : V, z₁ ∈ X \ {x₁, x₂} ∧ z₂ ∈ X \ {x₁, x₂} ∧ z₁ ≠ z₂ ∧
      ({x₂, z₁, z₂} : Finset V) ∈ G.edges := by
  obtain ⟨z₁, z₂, _, _, hnd, hmem, he0, _⟩ := exists_ext_two_of_one hnc
  have hz₁ := mem_sdiff.mp (hmem z₁ (by simp)); have hz₂ := mem_sdiff.mp (hmem z₂ (by simp))
  have hnot_x₁ : x₁ ∉ ({x₂, z₁, z₂} : Finset V) := fun hx₁f ↦ haX <| by
    have heq := hlin.eq_of_pair_subset hg he0 hx₁₂
      (by rw [hg_eq]; simp) (by rw [hg_eq]; simp) hx₁f (by simp)
    have ha_in : a ∈ ({x₂, z₁, z₂} : Finset V) := heq ▸ by rw [hg_eq]; simp
    simp only [mem_insert, mem_singleton] at ha_in
    rcases ha_in with rfl | rfl | rfl <;> [exact hx₂; exact hz₁.1; exact hz₂.1]
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnd
  refine ⟨z₁, z₂, mem_sdiff.mpr ⟨hz₁.1, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hnot_x₁ (by simp [h]), mem_singleton.not.mp hz₁.2⟩⟩,
    mem_sdiff.mpr ⟨hz₂.1, by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hnot_x₁ (by simp [h]), mem_singleton.not.mp hz₂.2⟩⟩,
    hnd.2.1.1, he0⟩

private lemma inter_eq_pair_of_triple [DecidableEq V] {X : Finset V} {a x₁ x₂ : V}
    (ha : a ∉ X) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) : ({a, x₁, x₂} : Finset V) ∩ X = {x₁, x₂} := by
  ext z; simp only [mem_inter, mem_insert, mem_singleton]
  exact ⟨fun ⟨h, hzX⟩ ↦ h.elim (fun hza ↦ absurd (hza ▸ hzX) ha) id,
    fun h ↦ ⟨Or.inr h, h.elim (· ▸ hx₁) (· ▸ hx₂)⟩⟩

private lemma exists_ext_two_of_two [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) {X g : Finset V} (hconnX : (G.restrict X).toHypergraph.IsConnected)
    {a x₁ x₂ : V} (hg : g ∈ G.edges) (haX : a ∉ X) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hx₁₂ : x₁ ≠ x₂) (hg_eq : g = {a, x₁, x₂})
    (hnp : ¬ IsCenterPair (G.restrict X) ((g ∩ X).subtype (· ∈ X))) :
    ∃ y₀ y₁ z₁ z₂ z₃ z₄ : V, ({y₀, y₁} : Finset V) = {x₁, x₂} ∧
      ([y₀, y₁, z₁, z₂, z₃, z₄] : List V).Nodup ∧
      (∀ z ∈ ([z₁, z₂, z₃, z₄] : List V), z ∈ X \ {x₁, x₂}) ∧
      ({y₁, z₁, z₂} : Finset V) ∈ G.edges ∧ ({z₂, z₃, z₄} : Finset V) ∈ G.edges := by
  have hgX : g ∩ X = {x₁, x₂} := hg_eq ▸ inter_eq_pair_of_triple haX hx₁ hx₂
  rw [hgX, isCenterPair_subtype_restrict_iff_induce (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption),
    isCenterPair_pair_iff hx₁₂] at hnp
  have hnadj : ∀ f ∈ (G.induce X).edges, ¬ (x₁ ∈ f ∧ x₂ ∈ f) := fun f hf ⟨h1, h2⟩ ↦ by
    rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfX⟩
    exact haX (hfX (hlin.eq_of_pair_subset hg hfG hx₁₂ (by rw [hg_eq]; simp)
      (by rw [hg_eq]; simp) h1 h2 ▸ by rw [hg_eq]; simp))
  push Not at hnp
  obtain ⟨f₀, hf₀, hx₁_f₀, hx₂_f₀⟩ := hnp fun ⟨s, hs, h1, h2⟩ ↦ by
    rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨f, hf, rfl⟩; exact hnadj f hf ⟨h1, h2⟩
  rcases mem_induce_edges_iff.mp hf₀ with ⟨hf₀G, hf₀X⟩
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [G.edge_card f₀ hf₀G]; decide)
  let P : ↥X → Prop := fun q ↦ q.1 = x₁ ∨ q.1 = x₂ ∨
    ∃ h ∈ (G.induce X).edges, (x₁ ∈ h ∨ x₂ ∈ h) ∧ q.1 ∈ h
  obtain ⟨f₁, hf₁, f₂, hf₂, z₂, h12, hx₁_f₂, hx₂_f₂, hz₂_f₁, hz₂_f₂⟩ :
      ∃ f₁ ∈ (G.induce X).edges, ∃ f₂ ∈ (G.induce X).edges, ∃ z₂ : V,
        (x₁ ∈ f₁ ∨ x₂ ∈ f₁) ∧ x₁ ∉ f₂ ∧ x₂ ∉ f₂ ∧ z₂ ∈ f₁ ∧ z₂ ∈ f₂ := by
    by_cases hPz₀ : P ⟨z₀, hf₀X hz₀⟩
    · rcases hPz₀ with h1 | h2 | ⟨f₁, hf₁, h12, hz₀₁⟩
      · exact absurd (h1 ▸ hz₀) hx₁_f₀
      · exact absurd (h2 ▸ hz₀) hx₂_f₀
      · exact ⟨f₁, hf₁, f₀, hf₀, z₀, h12, hx₁_f₀, hx₂_f₀, hz₀₁, hz₀⟩
    · obtain ⟨q₁, q₂, hPq₁, hnotPq₂, ⟨s, hs, hq₁s, hq₂s⟩⟩ := exists_adj_boundary
        (hconnX.2 (by simp : (⟨x₁, hx₁⟩ : ↥X) ∈ _) (by simp : (⟨z₀, hf₀X hz₀⟩ : ↥X) ∈ _)).2.2
        (Or.inl rfl) hPz₀
      rw [toHypergraph_edgeSet] at hs; rcases hs with ⟨f₂', hf₂', rfl⟩
      let f₂ := f₂'.map (Function.Embedding.subtype _)
      have hf₂ : f₂ ∈ (G.induce X).edges := mem_induce_edges_iff.mpr
        ⟨mem_edges_restrict_iff.mp hf₂',
          fun _ hw ↦ by rcases mem_map.mp hw with ⟨p, _, rfl⟩; exact p.2⟩
      have hnot12 : ¬ (x₁ ∈ f₂ ∨ x₂ ∈ f₂) := fun h12 ↦
        hnotPq₂ (Or.inr (Or.inr ⟨f₂, hf₂, h12, mem_map_of_mem _ hq₂s⟩))
      have hq₁_f₂ : q₁.1 ∈ f₂ := mem_map_of_mem _ hq₁s
      rcases hPq₁ with h1 | h2 | ⟨f₁, hf₁, h12, hq₁_f₁⟩
      · exact absurd (Or.inl (h1 ▸ hq₁_f₂)) hnot12
      · exact absurd (Or.inr (h2 ▸ hq₁_f₂)) hnot12
      · exact ⟨f₁, hf₁, f₂, hf₂, q₁.1, h12, fun h ↦ hnot12 (Or.inl h),
          fun h ↦ hnot12 (Or.inr h), hq₁_f₁, hq₁_f₂⟩
  rcases mem_induce_edges_iff.mp hf₁ with ⟨hf₁G, hf₁X⟩
  rcases mem_induce_edges_iff.mp hf₂ with ⟨hf₂G, hf₂X⟩
  obtain ⟨y₀, y₁, hy_set, hy₀₁, hy₁_f₁, hy₀_f₁, hy₀_f₂, hy₁_f₂⟩ :
      ∃ y₀ y₁ : V, ({y₀, y₁} : Finset V) = {x₁, x₂} ∧ y₀ ≠ y₁ ∧
        y₁ ∈ f₁ ∧ y₀ ∉ f₁ ∧ y₀ ∉ f₂ ∧ y₁ ∉ f₂ := h12.elim
    (fun h ↦ ⟨x₂, x₁, by ext w; simp [or_comm], hx₁₂.symm, h,
      fun h' ↦ hnadj f₁ hf₁ ⟨h, h'⟩, hx₂_f₂, hx₁_f₂⟩)
    (fun h ↦ ⟨x₁, x₂, rfl, hx₁₂, h, fun h' ↦ hnadj f₁ hf₁ ⟨h', h⟩, hx₁_f₂, hx₂_f₂⟩)
  have hy₁_ne_z₂ : y₁ ≠ z₂ := fun h ↦ hy₁_f₂ (h ▸ hz₂_f₂)
  have hf₁₂_ne : f₁ ≠ f₂ := fun h ↦ hy₁_f₂ (h ▸ hy₁_f₁)
  obtain ⟨z₁, hz₁_y₁, hz₁_z₂, hf₁_eq⟩ := exists_third_of_two_mem_edge hf₁G hy₁_ne_z₂ hy₁_f₁ hz₂_f₁
  obtain ⟨z₃, z₄, hz₃₄, hz₃_z₂, hz₄_z₂, hf₂_eq⟩ := exists_other_two_of_mem_edge hf₂G hz₂_f₂
  have hdisj₁₂ : ∀ w ∈ f₂, w ∈ f₁ → w = z₂ := fun w hw₂ hw₁ ↦ by_contra fun hwz₂ ↦
    hf₁₂_ne (hlin.eq_of_pair_subset hf₁G hf₂G hwz₂ hw₁ hz₂_f₁ hw₂ hz₂_f₂)
  have hz₃_f₁ : z₃ ∉ f₁ := fun h ↦ hz₃_z₂ (hdisj₁₂ z₃ (by rw [hf₂_eq]; simp) h)
  have hz₄_f₁ : z₄ ∉ f₁ := fun h ↦ hz₄_z₂ (hdisj₁₂ z₄ (by rw [hf₂_eq]; simp) h)
  have hnd : ([y₀, y₁, z₁, z₂, z₃, z₄] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hy₀₁, fun h ↦ hy₀_f₁ (h ▸ by rw [hf₁_eq]; simp), fun h ↦ hy₀_f₂ (h ▸ hz₂_f₂),
        fun h ↦ hy₀_f₂ (h ▸ by rw [hf₂_eq]; simp), fun h ↦ hy₀_f₂ (h ▸ by rw [hf₂_eq]; simp)⟩,
      ⟨hz₁_y₁.symm, hy₁_ne_z₂, fun h ↦ hz₃_f₁ (h ▸ hy₁_f₁), fun h ↦ hz₄_f₁ (h ▸ hy₁_f₁)⟩,
      ⟨hz₁_z₂, fun h ↦ hz₃_f₁ (h ▸ by rw [hf₁_eq]; simp),
        fun h ↦ hz₄_f₁ (h ▸ by rw [hf₁_eq]; simp)⟩, ⟨hz₃_z₂.symm, hz₄_z₂.symm⟩, hz₃₄⟩
  refine ⟨y₀, y₁, z₁, z₂, z₃, z₄, hy_set, hnd, ?_, hf₁_eq ▸ hf₁G, hf₂_eq ▸ hf₂G⟩
  rw [← hy_set]; intro z hz; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
  rcases hz with h | h | h | h <;> subst z
  · refine mem_sdiff.mpr ⟨hf₁X (by rw [hf₁_eq]; simp), ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hy ↦ hy₀_f₁ (hy ▸ by rw [hf₁_eq]; simp), hz₁_y₁⟩
  · refine mem_sdiff.mpr ⟨hf₂X hz₂_f₂, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hy ↦ hy₀_f₂ (hy ▸ hz₂_f₂), hy₁_ne_z₂.symm⟩
  · refine mem_sdiff.mpr ⟨hf₂X (by rw [hf₂_eq]; simp), ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hy ↦ hy₀_f₂ (hy ▸ by rw [hf₂_eq]; simp), fun hy ↦ hz₃_f₁ (hy ▸ hy₁_f₁)⟩
  · refine mem_sdiff.mpr ⟨hf₂X (by rw [hf₂_eq]; simp), ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun hy ↦ hy₀_f₂ (hy ▸ by rw [hf₂_eq]; simp), fun hy ↦ hz₄_f₁ (hy ▸ hy₁_f₁)⟩

private lemma edgeConnectsSubsets_half [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G)
    {U_set V_set e : Finset V} (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hdisj : Disjoint U_set V_set) (heG : e ∈ G.edges)
    (hcU : #(e ∩ U_set) = 2) (hcV : #(e ∩ V_set) = 1)
    (hncU : ∀ u ∈ e ∩ U_set, ¬ IsCenter (G.induce U_set) u)
    (hncV : ∀ v ∈ e ∩ V_set, ¬ IsCenter (G.induce V_set) v) :
    IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set)) ∧
      ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩ := by
  obtain ⟨u₁, u₂, hu₁₂, heU_eq⟩ := card_eq_two.mp hcU
  obtain ⟨v₀, heV_eq⟩ := card_eq_one.mp hcV
  have hu₁ : u₁ ∈ e ∩ U_set := heU_eq ▸ mem_insert_self u₁ _
  have hu₂ : u₂ ∈ e ∩ U_set := heU_eq ▸ mem_insert_of_mem (mem_singleton_self u₂)
  have hv₀ : v₀ ∈ e ∩ V_set := heV_eq ▸ mem_singleton_self v₀
  have hu₁U := (mem_inter.mp hu₁).2; have hu₂U := (mem_inter.mp hu₂).2
  have hv₀V := (mem_inter.mp hv₀).2; have hv₀_notU : v₀ ∉ U_set := disjoint_right.mp hdisj hv₀V
  have hv₀_not_pair : v₀ ∉ ({u₁, u₂} : Finset V) := fun hm ↦ by
    rcases mem_insert.mp hm with rfl | h2
    · exact hv₀_notU hu₁U
    · exact hv₀_notU (mem_singleton.mp h2 ▸ hu₂U)
  have he_eq : e = {v₀, u₁, u₂} := (eq_of_subset_of_card_le
    (fun z hz ↦ by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        [exact (mem_inter.mp hv₀).1; exact (mem_inter.mp hu₁).1; exact (mem_inter.mp hu₂).1])
    (by rw [G.edge_card e heG, card_insert_of_notMem hv₀_not_pair, card_pair hu₁₂])).symm
  refine ⟨by_contra fun hnp ↦ ?_, fun v hv hve ↦ ?_⟩
  · obtain ⟨y₀, y₁, z₁, z₂, z₃, z₄, hy_set, hndU, hmemU, hf₁, hf₂⟩ :=
      exists_ext_two_of_two hlin hconnU heG hv₀_notU hu₁U hu₂U hu₁₂ he_eq hnp
    obtain ⟨q₁, q₂, q₃, q₄, hndV, hmemV, hg₁, hg₂⟩ := exists_ext_two_of_one (hncV v₀ hv₀)
    have hyU : ∀ w ∈ ({y₀, y₁} : Finset V), w ∈ U_set := by
      rw [hy_set]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hnd_all := nodup_disj_mid hdisj (L₁ := [z₄, z₃, z₂, z₁, y₁, y₀]) (L₂ := [])
      (L₃ := [v₀, q₁, q₂, q₃, q₄]) (nodup_reverse hndU) List.nodup_nil hndV
      (fun x hx ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact hyU _ (by simp)
        · exact hyU _ (by simp))
      (fun z hz ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hv₀V
        all_goals exact (mem_sdiff.mp (hmemV _ (by simp))).1) (by simp) (by simp)
    have he_mid : ({y₁, y₀, v₀} : Finset V) = e :=
      (triple_perm_210 v₀ y₀ y₁).trans ((congrArg (insert v₀) hy_set).trans he_eq.symm)
    exact not_p5_of_list hnp5 [z₄, z₃, z₂, z₁, y₁, y₀, v₀, q₁, q₂, q₃, q₄] rfl hnd_all
      (triple_perm_210 z₂ z₃ z₄ ▸ hf₂) (triple_perm_210 y₁ z₁ z₂ ▸ hf₁) (he_mid ▸ heG) hg₁ hg₂
  · have hvv₀ : v = v₀ := mem_singleton.mp (heV_eq ▸ mem_inter.mpr ⟨hve, hv⟩)
    subst v; rw [isKCenter_restrict_iff_induce hv₀V]; by_contra hn2
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, hndV, hmemV, hg₁, hg₂, hg₃⟩ := exists_ext_three_of_one hn2
    obtain ⟨z₁, z₂, hz₁, hz₂, hz₁₂, hf₁⟩ :=
      exists_ext_one_of_two hlin heG hv₀_notU hu₂U hu₁₂ he_eq (hncU u₂ hu₂)
    have hndU : ([z₂, z₁, u₂, u₁] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      have hz₁s := (mem_sdiff.mp hz₁).2; have hz₂s := (mem_sdiff.mp hz₂).2
      simp only [mem_insert, mem_singleton, not_or] at hz₁s hz₂s
      exact ⟨⟨hz₁₂.symm, hz₂s.2, hz₂s.1⟩, ⟨hz₁s.2, hz₁s.1⟩, hu₁₂.symm⟩
    have hnd_all := nodup_disj_mid hdisj (L₁ := [z₂, z₁, u₂, u₁]) (L₂ := [])
      (L₃ := [v₀, q₁, q₂, q₃, q₄, q₅, q₆]) hndU List.nodup_nil hndV
      (fun x hx ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp hz₂).1
        · exact (mem_sdiff.mp hz₁).1
        · exact hu₂U
        · exact hu₁U)
      (fun z hz ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hv₀V
        all_goals exact (mem_sdiff.mp (hmemV _ (by simp))).1) (by simp) (by simp)
    exact not_p5_of_list hnp5 [z₂, z₁, u₂, u₁, v₀, q₁, q₂, q₃, q₄, q₅, q₆] rfl hnd_all
      (triple_perm_210 u₂ z₁ z₂ ▸ hf₁) (triple_perm_210 v₀ u₁ u₂ ▸ he_eq ▸ heG) hg₁ hg₂ hg₃

/-- If a hyperedge `e` of a `P_5`-free linear `3`-graph `G` connects disjoint subsets
`U_set, V_set` with connected restrictions and contains no `1`-center of `G[U_set]` or
`G[V_set]`, then `e` consists of a center pair of one and a `2`-center of the other. -/
theorem edgeConnectsSubsets_of_not_isCenter [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G) {U_set V_set e : Finset V}
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (he : EdgeConnectsSubsets G U_set V_set e)
    (hncU : ∀ u ∈ e ∩ U_set, ¬ IsCenter (G.induce U_set) u)
    (hncV : ∀ v ∈ e ∩ V_set, ¬ IsCenter (G.induce V_set) v) :
    (#(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
      IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set)) ∧
      ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩) ∨
    (#(e ∩ V_set) = 2 ∧ #(e ∩ U_set) = 1 ∧
      IsCenterPair (G.restrict V_set) ((e ∩ V_set).subtype (· ∈ V_set)) ∧
      ∀ (u : V) (hu : u ∈ U_set), u ∈ e → IsKCenter (G.restrict U_set) 2 ⟨u, hu⟩) := by
  rcases (edgeConnectsSubsets_def G U_set V_set e).mp he with ⟨hdisj, heG, hneU, hneV⟩
  have hposU : 1 ≤ #(e ∩ U_set) := card_pos.mpr hneU
  have hposV : 1 ≤ #(e ∩ V_set) := card_pos.mpr hneV
  have hsum : #(e ∩ U_set) + #(e ∩ V_set) ≤ 3 := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      ← G.edge_card e heG]; exact card_le_card (union_subset inter_subset_left inter_subset_left)
  rcases (by omega : (#(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1) ∨
      (#(e ∩ V_set) = 2 ∧ #(e ∩ U_set) = 1) ∨
      (#(e ∩ U_set) = 1 ∧ #(e ∩ V_set) = 1)) with ⟨hcU, hcV⟩ | ⟨hcV, hcU⟩ | ⟨hcU, hcV⟩
  · have h := edgeConnectsSubsets_half hlin hnp5 hconnU hdisj heG hcU hcV hncU hncV
    exact Or.inl ⟨hcU, hcV, h.1, h.2⟩
  · have h := edgeConnectsSubsets_half hlin hnp5 hconnV hdisj.symm heG hcV hcU hncV hncU
    exact Or.inr ⟨hcV, hcU, h.1, h.2⟩
  · exfalso
    obtain ⟨u₀, hu₀_eq⟩ := card_eq_one.mp hcU; obtain ⟨v₀, hv₀_eq⟩ := card_eq_one.mp hcV
    have hu₀ : u₀ ∈ e ∩ U_set := hu₀_eq ▸ mem_singleton_self u₀
    have hv₀ : v₀ ∈ e ∩ V_set := hv₀_eq ▸ mem_singleton_self v₀
    have hu₀U := (mem_inter.mp hu₀).2; have hv₀V := (mem_inter.mp hv₀).2
    obtain ⟨m, hmu, hmv, he_eq⟩ := exists_third_of_two_mem_edge heG
      (disjoint_iff_ne.mp hdisj u₀ hu₀U v₀ hv₀V) (mem_inter.mp hu₀).1 (mem_inter.mp hv₀).1
    have hmU : m ∉ U_set := fun hm ↦ hmu (mem_singleton.mp (hu₀_eq ▸
      mem_inter.mpr ⟨by rw [he_eq]; simp, hm⟩))
    have hmV : m ∉ V_set := fun hm ↦ hmv (mem_singleton.mp (hv₀_eq ▸
      mem_inter.mpr ⟨by rw [he_eq]; simp, hm⟩))
    obtain ⟨z₁, z₂, z₃, z₄, hndU, hmemU, hf₁, hf₂⟩ := exists_ext_two_of_one (hncU u₀ hu₀)
    obtain ⟨q₁, q₂, q₃, q₄, hndV, hmemV, hg₁, hg₂⟩ := exists_ext_two_of_one (hncV v₀ hv₀)
    have hnd_all := nodup_disj_mid hdisj (L₁ := [z₄, z₃, z₂, z₁, u₀]) (L₂ := [m])
      (L₃ := [v₀, q₁, q₂, q₃, q₄]) (nodup_reverse hndU) (List.nodup_singleton m) hndV
      (fun x hx ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact hu₀U)
      (fun z hz ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hv₀V
        all_goals exact (mem_sdiff.mp (hmemV _ (by simp))).1)
      (fun _ hy ↦ List.mem_singleton.mp hy ▸ hmU) (fun _ hy ↦ List.mem_singleton.mp hy ▸ hmV)
    exact not_p5_of_list hnp5 [z₄, z₃, z₂, z₁, u₀, m, v₀, q₁, q₂, q₃, q₄] rfl hnd_all
      (triple_perm_210 z₂ z₃ z₄ ▸ hf₂) (triple_perm_210 u₀ z₁ z₂ ▸ hf₁) (he_eq ▸ heG) hg₁ hg₂

/-- If a hyperedge `e` of a `P_5`-free linear `3`-graph `G` connects disjoint subsets
`U_set, V_set` with connected restrictions, then either one restriction is a loose star or `e`
consists of a center pair of one and a `2`-center of the other. -/
theorem edgeConnectsSubsets_centers [Finite V] [DecidableEq V] {G : UniformHypergraph 3 V}
    (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G) {U_set V_set e : Finset V}
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (he : EdgeConnectsSubsets G U_set V_set e) :
    IsStarSubgraph (G.restrict U_set) ∨ IsStarSubgraph (G.restrict V_set) ∨
      (#(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
        IsCenterPair (G.restrict U_set) ((e ∩ U_set).subtype (· ∈ U_set)) ∧
        ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter (G.restrict V_set) 2 ⟨v, hv⟩) ∨
      (#(e ∩ V_set) = 2 ∧ #(e ∩ U_set) = 1 ∧
        IsCenterPair (G.restrict V_set) ((e ∩ V_set).subtype (· ∈ V_set)) ∧
        ∀ (u : V) (hu : u ∈ U_set), u ∈ e → IsKCenter (G.restrict U_set) 2 ⟨u, hu⟩) := by
  by_cases hsU : IsStarSubgraph (G.restrict U_set); · exact Or.inl hsU
  by_cases hsV : IsStarSubgraph (G.restrict V_set); · exact Or.inr (Or.inl hsV)
  exact Or.inr (Or.inr (edgeConnectsSubsets_of_not_isCenter hlin hnp5 hconnU hconnV he
    (fun u hu hc ↦ hsU ((isStarSubgraph_iff_exists_isCenter (hlin.restrict U_set) hconnU).mpr
      ⟨⟨u, (mem_inter.mp hu).2⟩, (isCenter_restrict_iff_induce (mem_inter.mp hu).2).mpr hc⟩))
    (fun v hv hc ↦ hsV ((isStarSubgraph_iff_exists_isCenter (hlin.restrict V_set) hconnV).mpr
      ⟨⟨v, (mem_inter.mp hv).2⟩, (isCenter_restrict_iff_induce (mem_inter.mp hv).2).mpr hc⟩))))

/-- If a hyperedge `e` of `G` connects disjoint subsets `U_set, V_set` carrying connected
subhypergraphs `U_sub ⊆ G.restrict U_set` and `V_sub ⊆ G.restrict V_set` and contains no
`1`-center of `U_sub` or `V_sub`, then `e` consists of a center pair of one and a `2`-center of
the other. -/
theorem edgeConnectsSubsets_subhypergraph_of_not_isCenter [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G)
    {U_set V_set e : Finset V} {U_sub : UniformHypergraph 3 ↥U_set}
    {V_sub : UniformHypergraph 3 ↥V_set}
    (hU_sub : U_sub.edges ⊆ (G.restrict U_set).edges)
    (hV_sub : V_sub.edges ⊆ (G.restrict V_set).edges)
    (hconnU : U_sub.toHypergraph.IsConnected) (hconnV : V_sub.toHypergraph.IsConnected)
    (he : EdgeConnectsSubsets G U_set V_set e)
    (hncU : ∀ (u : V) (hu : u ∈ U_set), u ∈ e → ¬ IsCenter U_sub ⟨u, hu⟩)
    (hncV : ∀ (v : V) (hv : v ∈ V_set), v ∈ e → ¬ IsCenter V_sub ⟨v, hv⟩) :
    (#(e ∩ U_set) = 2 ∧ #(e ∩ V_set) = 1 ∧
      IsCenterPair U_sub ((e ∩ U_set).subtype (· ∈ U_set)) ∧
      ∀ (v : V) (hv : v ∈ V_set), v ∈ e → IsKCenter V_sub 2 ⟨v, hv⟩) ∨
    (#(e ∩ V_set) = 2 ∧ #(e ∩ U_set) = 1 ∧
      IsCenterPair V_sub ((e ∩ V_set).subtype (· ∈ V_set)) ∧
      ∀ (u : V) (hu : u ∈ U_set), u ∈ e → IsKCenter U_sub 2 ⟨u, hu⟩) := by
  rcases (edgeConnectsSubsets_def G U_set V_set e).mp he with ⟨hdisj, heG, hneU, hneV⟩
  let EU : Finset (Finset V) := U_sub.edges.image fun f ↦ f.map (Function.Embedding.subtype _)
  let EV : Finset (Finset V) := V_sub.edges.image fun f ↦ f.map (Function.Embedding.subtype _)
  let E' : Finset (Finset V) := insert e (EU ∪ EV)
  have hE'_sub : E' ⊆ G.edges := fun f hf ↦ by
    rcases mem_insert.mp hf with rfl | hUV
    · exact heG
    · rcases mem_union.mp hUV with hfU | hfV
      · rcases mem_image.mp hfU with ⟨f₀, hf₀, rfl⟩
        exact mem_edges_restrict_iff.mp (hU_sub hf₀)
      · rcases mem_image.mp hfV with ⟨f₀, hf₀, rfl⟩
        exact mem_edges_restrict_iff.mp (hV_sub hf₀)
  let G' : UniformHypergraph 3 V := ⟨E', fun f hf ↦ G.edge_card f (hE'_sub hf)⟩
  have hnp5' : ¬ (loosePath 3 5).Embeds G' := fun hemb ↦ hnp5 <| by
    rcases (exists_isLinearPathSeq_iff_embeds_loosePath G' 5).mpr hemb with ⟨w, hw⟩
    rcases (isLinearPathSeq_def G' 5 w).mp hw with ⟨hinj, hed⟩
    exact (exists_isLinearPathSeq_iff_embeds_loosePath G 5).mp
      ⟨w, (isLinearPathSeq_def G 5 w).mpr ⟨hinj, fun j ↦ hE'_sub (hed j)⟩⟩
  have hG'U : G'.restrict U_set = U_sub := UniformHypergraph.ext <| by
    ext f₀; rw [mem_edges_restrict_iff]
    refine ⟨fun hf ↦ ?_, fun hf₀ ↦ mem_insert_of_mem (mem_union_left _
      (mem_image.mpr ⟨f₀, hf₀, rfl⟩))⟩
    rcases mem_insert.mp hf with hfe | hUV
    · rcases hneV with ⟨v, hv⟩; rcases mem_inter.mp hv with ⟨hve, hvV⟩
      rcases mem_map.mp (hfe.symm ▸ hve) with ⟨q, _, rfl⟩
      exact absurd hvV (disjoint_left.mp hdisj q.2)
    · rcases mem_union.mp hUV with hfU | hfV
      · rcases mem_image.mp hfU with ⟨g₀, hg₀, hmap⟩
        exact Finset.map_injective (Function.Embedding.subtype _) hmap ▸ hg₀
      · rcases mem_image.mp hfV with ⟨g₀, hg₀, hmap⟩
        obtain ⟨q, hq⟩ := card_pos.mp (by rw [V_sub.edge_card g₀ hg₀]; decide)
        rcases mem_map.mp (hmap ▸ mem_map_of_mem (Function.Embedding.subtype _) hq) with
          ⟨p, _, hpq⟩
        dsimp only [Function.Embedding.coe_subtype] at hpq
        exact absurd (hpq ▸ p.2) (disjoint_right.mp hdisj q.2)
  have hG'V : G'.restrict V_set = V_sub := UniformHypergraph.ext <| by
    ext f₀; rw [mem_edges_restrict_iff]
    refine ⟨fun hf ↦ ?_, fun hf₀ ↦ mem_insert_of_mem (mem_union_right _
      (mem_image.mpr ⟨f₀, hf₀, rfl⟩))⟩
    rcases mem_insert.mp hf with hfe | hUV
    · rcases hneU with ⟨u, hu⟩; rcases mem_inter.mp hu with ⟨hue, huU⟩
      rcases mem_map.mp (hfe.symm ▸ hue) with ⟨q, _, rfl⟩
      exact absurd huU (disjoint_right.mp hdisj q.2)
    · rcases mem_union.mp hUV with hfU | hfV
      · rcases mem_image.mp hfU with ⟨g₀, hg₀, hmap⟩
        obtain ⟨q, hq⟩ := card_pos.mp (by rw [U_sub.edge_card g₀ hg₀]; decide)
        rcases mem_map.mp (hmap ▸ mem_map_of_mem (Function.Embedding.subtype _) hq) with
          ⟨p, _, hpq⟩
        dsimp only [Function.Embedding.coe_subtype] at hpq
        exact absurd (hpq ▸ p.2) (disjoint_left.mp hdisj q.2)
      · rcases mem_image.mp hfV with ⟨g₀, hg₀, hmap⟩
        exact Finset.map_injective (Function.Embedding.subtype _) hmap ▸ hg₀
  have hres := edgeConnectsSubsets_of_not_isCenter (hlin.of_edges_subset hE'_sub) hnp5'
    (hG'U.symm ▸ hconnU) (hG'V.symm ▸ hconnV)
    ((edgeConnectsSubsets_def G' U_set V_set e).mpr ⟨hdisj, mem_insert_self e _, hneU, hneV⟩)
    (fun u hu hc ↦ hncU u (mem_inter.mp hu).2 (mem_inter.mp hu).1
      (hG'U ▸ (isCenter_restrict_iff_induce (mem_inter.mp hu).2).mpr hc))
    (fun v hv hc ↦ hncV v (mem_inter.mp hv).2 (mem_inter.mp hv).1
      (hG'V ▸ (isCenter_restrict_iff_induce (mem_inter.mp hv).2).mpr hc))
  rwa [hG'U, hG'V] at hres

/-- If a path `w` of length `k ≥ 2` in a `P_5`-free linear `3`-graph `G` connects disjoint
subsets `U_set, V_set` with connected restrictions and contains no `1`-center of `G[U_set]` or
`G[V_set]`, then `k = 2` and the endpoint intersections with `U_set` and `V_set` are center
pairs. -/
theorem connectsSubsets_length_ge_two_of_not_isCenter [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G)
    {U_set V_set W_set : Finset V} {k : ℕ} {w : Fin (2 * k + 1) → V} (hk : 2 ≤ k)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hc : ConnectsSubsets G U_set V_set W_set k w)
    (hncU : ∀ t : Fin (2 * k + 1), w t ∈ U_set → ¬ IsCenter (G.induce U_set) (w t))
    (hncV : ∀ t : Fin (2 * k + 1), w t ∈ V_set → ¬ IsCenter (G.induce V_set) (w t)) :
    k = 2 ∧
      #(({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Finset V) ∩ U_set) = 2 ∧
      IsCenterPair (G.restrict U_set)
        ((({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Finset V) ∩ U_set).subtype
          (· ∈ U_set)) ∧
      #(({w ⟨2 * k - 2, by omega⟩, w ⟨2 * k - 1, by omega⟩,
        w ⟨2 * k, by omega⟩} : Finset V) ∩ V_set) = 2 ∧
      IsCenterPair (G.restrict V_set)
        ((({w ⟨2 * k - 2, by omega⟩, w ⟨2 * k - 1, by omega⟩,
          w ⟨2 * k, by omega⟩} : Finset V) ∩ V_set).subtype (· ∈ V_set)) := by
  rcases (connectsSubsets_def G U_set V_set W_set k w).mp hc with
    ⟨_, hdisj, _, _, hw, i, hi_cases, s, hs_cases, hwU, hwV, _⟩
  rcases (isLinearPathSeq_def G k w).mp hw with ⟨hinj, hed⟩
  have hw0U : w ⟨0, by omega⟩ ∈ U_set :=
    (hwU _).mpr (by dsimp only; rcases hi_cases with rfl | rfl <;> omega)
  have hwkV : w ⟨2 * k, by omega⟩ ∈ V_set :=
    (hwV _).mpr (by dsimp only; rcases hs_cases with rfl | rfl <;> omega)
  have hexL1 : ∃ z₁ z₂ : V, z₁ ∈ U_set ∧ z₂ ∈ U_set ∧ z₁ ≠ z₂ ∧
      (∀ t : Fin (2 * k + 1), w t ≠ z₁ ∧ w t ≠ z₂) ∧
      ({z₂, z₁, w ⟨0, by omega⟩} : Finset V) ∈ G.edges := by
    rcases hi_cases with rfl | rfl
    · obtain ⟨z₁, z₂, _, _, hnd, hmem, he0, _⟩ := exists_ext_two_of_one (hncU _ hw0U)
      have hz₁ := mem_sdiff.mp (hmem z₁ (by simp)); have hz₂ := mem_sdiff.mp (hmem z₂ (by simp))
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnd
      refine ⟨z₁, z₂, hz₁.1, hz₂.1, hnd.2.1.1, fun t ↦ ?_, triple_perm_210 _ z₁ z₂ ▸ he0⟩
      by_cases ht0 : t.1 = 0
      · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0]
        exact ⟨Ne.symm (mem_singleton.not.mp hz₁.2), Ne.symm (mem_singleton.not.mp hz₂.2)⟩
      · have hnot : w t ∉ U_set := fun hm ↦ by have := (hwU t).mp hm; omega
        exact ⟨fun h ↦ hnot (h ▸ hz₁.1), fun h ↦ hnot (h ▸ hz₂.1)⟩
    · have hw1U : w ⟨1, by omega⟩ ∈ U_set := (hwU _).mpr (by dsimp only; omega)
      have hw2_notU : w ⟨2, by omega⟩ ∉ U_set := fun hm ↦ by
        have := (hwU _).mp hm; dsimp only at this; omega
      have he0 : ({w ⟨2, by omega⟩, w ⟨1, by omega⟩, w ⟨0, by omega⟩} : Finset V) ∈ G.edges := by
        simpa [triple_perm_210] using hed ⟨0, by omega⟩
      obtain ⟨z₁, z₂, hz₁, hz₂, hz₁₂, hf₁⟩ := exists_ext_one_of_two hlin he0 hw2_notU hw0U
        (hinj.ne (by intro h; exact absurd (Fin.mk.inj h) (by omega))) rfl (hncU _ hw0U)
      have hz₁s := mem_sdiff.mp hz₁; have hz₂s := mem_sdiff.mp hz₂
      refine ⟨z₁, z₂, hz₁s.1, hz₂s.1, hz₁₂, fun t ↦ ?_, triple_perm_210 _ z₁ z₂ ▸ hf₁⟩
      by_cases ht2 : t.1 < 2
      · rcases (by omega : t.1 = 0 ∨ t.1 = 1) with h | h <;>
          (rw [show t = ⟨_, by omega⟩ from Fin.ext h]
           exact ⟨fun he ↦ hz₁s.2 (by simp [he.symm]), fun he ↦ hz₂s.2 (by simp [he.symm])⟩)
      · have hnot : w t ∉ U_set := fun hm ↦ ht2 ((hwU t).mp hm)
        exact ⟨fun h ↦ hnot (h ▸ hz₁s.1), fun h ↦ hnot (h ▸ hz₂s.1)⟩
  have hexR1 : ∃ q₁ q₂ : V, q₁ ∈ V_set ∧ q₂ ∈ V_set ∧ q₁ ≠ q₂ ∧
      (∀ t : Fin (2 * k + 1), w t ≠ q₁ ∧ w t ≠ q₂) ∧
      ({w ⟨2 * k, by omega⟩, q₁, q₂} : Finset V) ∈ G.edges := by
    rcases hs_cases with rfl | rfl
    · obtain ⟨q₁, q₂, _, _, hnd, hmem, hg0, _⟩ := exists_ext_two_of_one (hncV _ hwkV)
      have hq₁ := mem_sdiff.mp (hmem q₁ (by simp)); have hq₂ := mem_sdiff.mp (hmem q₂ (by simp))
      simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hnd
      refine ⟨q₁, q₂, hq₁.1, hq₂.1, hnd.2.1.1, fun t ↦ ?_, hg0⟩
      by_cases htk : t.1 = 2 * k
      · rw [show t = ⟨2 * k, by omega⟩ from Fin.ext htk]
        exact ⟨Ne.symm (mem_singleton.not.mp hq₁.2), Ne.symm (mem_singleton.not.mp hq₂.2)⟩
      · have hnot : w t ∉ V_set := fun hm ↦ by have := (hwV t).mp hm; omega
        exact ⟨fun h ↦ hnot (h ▸ hq₁.1), fun h ↦ hnot (h ▸ hq₂.1)⟩
    · have hwk1V : w ⟨2 * k - 1, by omega⟩ ∈ V_set := (hwV _).mpr (by dsimp only; omega)
      have hwk2_notV : w ⟨2 * k - 2, by omega⟩ ∉ V_set := fun hm ↦ by
        have := (hwV _).mp hm; dsimp only at this; omega
      have he_last : ({w ⟨2 * k - 2, by omega⟩, w ⟨2 * k - 1, by omega⟩,
          w ⟨2 * k, by omega⟩} : Finset V) ∈ G.edges := by
        have h := hed ⟨k - 1, by omega⟩
        have h0 : (⟨2 * (k - 1), by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h1 : (⟨2 * (k - 1) + 1, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨2 * (k - 1) + 2, by omega⟩ : Fin (2 * k + 1)) = ⟨2 * k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only at h; rwa [h0, h1, h2] at h
      obtain ⟨q₁, q₂, hq₁, hq₂, hq₁₂, hg₁⟩ := exists_ext_one_of_two hlin he_last hwk2_notV hwkV
        (hinj.ne (by intro h; exact absurd (Fin.mk.inj h) (by omega))) rfl (hncV _ hwkV)
      have hq₁s := mem_sdiff.mp hq₁; have hq₂s := mem_sdiff.mp hq₂
      refine ⟨q₁, q₂, hq₁s.1, hq₂s.1, hq₁₂, fun t ↦ ?_, hg₁⟩
      by_cases htk : 2 * k - 1 ≤ t.1
      · rcases (by have := t.2; omega : t.1 = 2 * k - 1 ∨ t.1 = 2 * k) with h | h <;>
          (rw [show t = ⟨_, by omega⟩ from Fin.ext h]
           exact ⟨fun he ↦ hq₁s.2 (by simp [he.symm]), fun he ↦ hq₂s.2 (by simp [he.symm])⟩)
      · have hnot : w t ∉ V_set := fun hm ↦ by have := (hwV t).mp hm; omega
        exact ⟨fun h ↦ hnot (h ▸ hq₁s.1), fun h ↦ hnot (h ▸ hq₂s.1)⟩
  obtain ⟨z₁, z₂, hz₁U, hz₂U, hz₁₂, hzne, hfL⟩ := hexL1
  obtain ⟨q₁, q₂, hq₁V, hq₂V, hq₁₂, hqne, hgR⟩ := hexR1
  have hk2 : k = 2 := by
    by_contra hk_ne
    by_cases hk4 : 4 ≤ k
    · let L : List V := [z₂, z₁, w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩,
        w ⟨3, by omega⟩, w ⟨4, by omega⟩, w ⟨5, by omega⟩, w ⟨6, by omega⟩,
        w ⟨7, by omega⟩, w ⟨8, by omega⟩]
      have hnd9 : ([w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩, w ⟨3, by omega⟩,
          w ⟨4, by omega⟩, w ⟨5, by omega⟩, w ⟨6, by omega⟩, w ⟨7, by omega⟩,
          w ⟨8, by omega⟩] : List V).Nodup := by
        simpa [List.ofFn_succ] using (List.nodup_ofFn.mpr
          (fun a b (hab : w ⟨a.1, by omega⟩ = w ⟨b.1, by omega⟩) ↦
            Fin.ext (Fin.mk.inj (hinj hab))) : (List.ofFn fun a : Fin 9 ↦ w ⟨a.1, by omega⟩).Nodup)
      have hndL : L.Nodup := List.nodup_cons.mpr ⟨by simp [hz₁₂.symm, (hzne _).2.symm],
        List.nodup_cons.mpr ⟨by simp [(hzne _).1.symm], hnd9⟩⟩
      exact not_p5_of_list hnp5 L rfl hndL hfL (hed ⟨0, by omega⟩) (hed ⟨1, by omega⟩)
        (hed ⟨2, by omega⟩) (hed ⟨3, by omega⟩)
    · have hk3 : k = 3 := by omega
      subst hk3; let Lw : List V := [w 0, w 1, w 2, w 3, w 4, w 5, w 6]
      have hnd7 : Lw.Nodup := by simpa [Lw, List.ofFn_succ] using List.nodup_ofFn.mpr hinj
      have hmemLw : ∀ x ∈ Lw, ∃ t : Fin 7, w t = x := fun x hx ↦ by
        simp only [Lw, List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      have hnd_all := nodup_three_lists (L₁ := [z₂, z₁]) (L₂ := Lw) (L₃ := [q₁, q₂])
        (by simp [hz₁₂.symm]) hnd7 (by simp [hq₁₂])
        (fun x hx y hy hxy ↦ by
          obtain ⟨t, rfl⟩ := hmemLw y hy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl <;> [exact (hzne t).2 hxy.symm; exact (hzne t).1 hxy.symm])
        (fun x hx z hz hxz ↦ by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hz
          rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
          · exact disjoint_left.mp hdisj hz₂U (hxz ▸ hq₁V)
          · exact disjoint_left.mp hdisj hz₂U (hxz ▸ hq₂V)
          · exact disjoint_left.mp hdisj hz₁U (hxz ▸ hq₁V)
          · exact disjoint_left.mp hdisj hz₁U (hxz ▸ hq₂V))
        (fun y hy z hz hyz ↦ by
          obtain ⟨t, rfl⟩ := hmemLw y hy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
          rcases hz with rfl | rfl <;> [exact (hqne t).1 hyz; exact (hqne t).2 hyz])
      exact not_p5_of_list hnp5 [z₂, z₁, w 0, w 1, w 2, w 3, w 4, w 5, w 6, q₁, q₂] rfl hnd_all
        hfL (hed 0) (hed 1) (hed 2) hgR
  subst hk2
  have he0G : ({w 0, w 1, w 2} : Finset V) ∈ G.edges := hed 0
  have he1G : ({w 2, w 3, w 4} : Finset V) ∈ G.edges := hed 1
  have hw2_notU : w 2 ∉ U_set := fun hm ↦ by
    have := (hwU 2).mp hm; rcases hi_cases with rfl | rfl <;> (change 2 < _ at this; omega)
  have hw2_notV : w 2 ∉ V_set := fun hm ↦ by
    have := (hwV 2).mp hm; rcases hs_cases with rfl | rfl <;> (change _ ≤ 2 at this; omega)
  have hw3_notU : w 3 ∉ U_set := fun hm ↦ by
    have := (hwU 3).mp hm; rcases hi_cases with rfl | rfl <;> (change 3 < _ at this; omega)
  have hw4_notU : w 4 ∉ U_set := fun hm ↦ by
    have := (hwU 4).mp hm; rcases hi_cases with rfl | rfl <;> (change 4 < _ at this; omega)
  have hw0_notV : w 0 ∉ V_set := fun hm ↦ by
    have := (hwV 0).mp hm; rcases hs_cases with rfl | rfl <;> (change _ ≤ 0 at this; omega)
  have hw1_notV : w 1 ∉ V_set := fun hm ↦ by
    have := (hwV 1).mp hm; rcases hs_cases with rfl | rfl <;> (change _ ≤ 1 at this; omega)
  have hi2 : i = 2 := hi_cases.elim (fun hi1 ↦ False.elim <| by
    subst hi1
    obtain ⟨u₁, u₂, u₃, u₄, hndU, hmemU, hf₁, hf₂⟩ := exists_ext_two_of_one (hncU 0 hw0U)
    have hw1_notU : w 1 ∉ U_set := fun hm ↦ by have := (hwU 1).mp hm; change 1 < 1 at this; omega
    have hnd_right : ([w 1, w 2, w 3, w 4, q₁, q₂] : List V).Nodup := by
      rw [show ([w 1, w 2, w 3, w 4, q₁, q₂] : List V) = [w 1, w 2, w 3, w 4] ++ [q₁, q₂] from rfl,
        List.nodup_append]
      refine ⟨by simp [hinj.ne (by decide : (1 : Fin 5) ≠ 2), hinj.ne (by decide : (1 : Fin 5) ≠ 3),
          hinj.ne (by decide : (1 : Fin 5) ≠ 4), hinj.ne (by decide : (2 : Fin 5) ≠ 3),
          hinj.ne (by decide : (2 : Fin 5) ≠ 4), hinj.ne (by decide : (3 : Fin 5) ≠ 4)],
        by simp [hq₁₂], fun x hx y hy ↦ ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact (hqne _).1 | exact (hqne _).2
    have hnd_all := nodup_three_lists (L₁ := [u₄, u₃, u₂, u₁, w 0])
      (L₂ := [w 1, w 2, w 3, w 4, q₁, q₂]) (L₃ := []) (nodup_reverse hndU) hnd_right List.nodup_nil
      (fun x hx y hy hxy ↦ by
        have hxU : x ∈ U_set := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact (mem_sdiff.mp (hmemU _ (by simp))).1
          · exact (mem_sdiff.mp (hmemU _ (by simp))).1
          · exact (mem_sdiff.mp (hmemU _ (by simp))).1
          · exact (mem_sdiff.mp (hmemU _ (by simp))).1
          · exact hw0U
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hw1_notU (hxy ▸ hxU)
        · exact hw2_notU (hxy ▸ hxU)
        · exact hw3_notU (hxy ▸ hxU)
        · exact hw4_notU (hxy ▸ hxU)
        · exact disjoint_left.mp hdisj hxU (hxy ▸ hq₁V)
        · exact disjoint_left.mp hdisj hxU (hxy ▸ hq₂V)) (by simp) (by simp)
    exact not_p5_of_list hnp5 [u₄, u₃, u₂, u₁, w 0, w 1, w 2, w 3, w 4, q₁, q₂] rfl hnd_all
      (triple_perm_210 u₂ u₃ u₄ ▸ hf₂) (triple_perm_210 (w 0) u₁ u₂ ▸ hf₁) he0G he1G hgR) id
  have hs2 : s = 2 := hs_cases.elim (fun hs1 ↦ False.elim <| by
    subst hs1
    obtain ⟨v₁, v₂, v₃, v₄, hndV, hmemV, hg₁, hg₂⟩ := exists_ext_two_of_one (hncV 4 hwkV)
    have hw3_notV : w 3 ∉ V_set := fun hm ↦ by have := (hwV 3).mp hm; change 4 ≤ 3 at this; omega
    have hnd_left : ([z₂, z₁, w 0, w 1, w 2, w 3] : List V).Nodup := by
      rw [show ([z₂, z₁, w 0, w 1, w 2, w 3] : List V) =
        [z₂, z₁] ++ [w 0, w 1, w 2, w 3] from rfl, List.nodup_append]
      refine ⟨by simp [hz₁₂.symm],
        by simp [hinj.ne (by decide : (0 : Fin 5) ≠ 1), hinj.ne (by decide : (0 : Fin 5) ≠ 2),
          hinj.ne (by decide : (0 : Fin 5) ≠ 3), hinj.ne (by decide : (1 : Fin 5) ≠ 2),
          hinj.ne (by decide : (1 : Fin 5) ≠ 3), hinj.ne (by decide : (2 : Fin 5) ≠ 3)],
        fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        first | exact (hzne _).2 hxy.symm | exact (hzne _).1 hxy.symm
    have hnd_all := nodup_three_lists (L₁ := [z₂, z₁, w 0, w 1, w 2, w 3])
      (L₂ := [w 4, v₁, v₂, v₃, v₄]) (L₃ := []) hnd_left hndV List.nodup_nil
      (fun x hx y hy hxy ↦ by
        have hyV : y ∈ V_set := by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hwkV
          all_goals exact (mem_sdiff.mp (hmemV _ (by simp))).1
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact disjoint_left.mp hdisj hz₂U (hxy ▸ hyV)
        · exact disjoint_left.mp hdisj hz₁U (hxy ▸ hyV)
        · exact hw0_notV (hxy.symm ▸ hyV)
        · exact hw1_notV (hxy.symm ▸ hyV)
        · exact hw2_notV (hxy.symm ▸ hyV)
        · exact hw3_notV (hxy.symm ▸ hyV)) (by simp) (by simp)
    exact not_p5_of_list hnp5 [z₂, z₁, w 0, w 1, w 2, w 3, w 4, v₁, v₂, v₃, v₄] rfl hnd_all
      hfL he0G he1G hg₁ hg₂) id
  have hw1U : w 1 ∈ U_set := (hwU 1).mpr (by rw [hi2]; decide)
  have hw3V : w 3 ∈ V_set := (hwV 3).mpr (by rw [hs2]; decide)
  have he0U_eq : ({w 0, w 1, w 2} : Finset V) ∩ U_set = {w 0, w 1} := by
    rw [← triple_perm_201 (w 0) (w 1) (w 2)]; exact inter_eq_pair_of_triple hw2_notU hw0U hw1U
  have he1V_eq : ({w 2, w 3, w 4} : Finset V) ∩ V_set = {w 3, w 4} :=
    inter_eq_pair_of_triple hw2_notV hw3V hwkV
  refine ⟨rfl, by rw [show ({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Finset V) =
      {w 0, w 1, w 2} from rfl, he0U_eq, card_pair (hinj.ne (by decide : (0 : Fin 5) ≠ 1))],
    by_contra fun hnpU ↦ ?_,
    by rw [show ({w ⟨2, by omega⟩, w ⟨3, by omega⟩, w ⟨4, by omega⟩} : Finset V) =
      {w 2, w 3, w 4} from rfl, he1V_eq, card_pair (hinj.ne (by decide : (3 : Fin 5) ≠ 4))],
    by_contra fun hnpV ↦ ?_⟩
  · obtain ⟨y₀, y₁, u₁, u₂, u₃, u₄, hy_set, hndU, hmemU, hf₁, hf₂⟩ :=
      exists_ext_two_of_two hlin hconnU he0G hw2_notU hw0U hw1U
        (hinj.ne (by decide : (0 : Fin 5) ≠ 1)) (triple_perm_201 (w 0) (w 1) (w 2)).symm hnpU
    have hyU : ∀ x ∈ ({y₀, y₁} : Finset V), x ∈ U_set := by
      rw [hy_set]; intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hnd_all := nodup_disj_mid hdisj (L₁ := [u₄, u₃, u₂, u₁, y₁, y₀]) (L₂ := [w 2])
      (L₃ := [w 3, w 4, q₁, q₂]) (nodup_reverse hndU) (List.nodup_singleton _)
      (by simp [hinj.ne (by decide : (3 : Fin 5) ≠ 4), (hqne 3).1, (hqne 3).2,
        (hqne 4).1, (hqne 4).2, hq₁₂])
      (fun x hx ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact (mem_sdiff.mp (hmemU _ (by simp))).1
        · exact hyU _ (by simp)
        · exact hyU _ (by simp))
      (fun z hz ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption)
      (fun _ hy ↦ List.mem_singleton.mp hy ▸ hw2_notU)
      (fun _ hy ↦ List.mem_singleton.mp hy ▸ hw2_notV)
    have he0_mid : ({y₁, y₀, w 2} : Finset V) = {w 0, w 1, w 2} :=
      (triple_perm_210 (w 2) y₀ y₁).trans
        ((congrArg (insert (w 2)) hy_set).trans (triple_perm_201 (w 0) (w 1) (w 2)))
    exact not_p5_of_list hnp5 [u₄, u₃, u₂, u₁, y₁, y₀, w 2, w 3, w 4, q₁, q₂] rfl hnd_all
      (triple_perm_210 u₂ u₃ u₄ ▸ hf₂) (triple_perm_210 y₁ u₁ u₂ ▸ hf₁) (he0_mid ▸ he0G) he1G hgR
  · obtain ⟨y₀, y₁, v₁, v₂, v₃, v₄, hy_set, hndV, hmemV, hg₁, hg₂⟩ :=
      exists_ext_two_of_two hlin hconnV he1G hw2_notV hw3V hwkV
        (hinj.ne (by decide : (3 : Fin 5) ≠ 4)) rfl hnpV
    have hyV : ∀ z ∈ ({y₀, y₁} : Finset V), z ∈ V_set := by
      rw [hy_set]; intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hnd_all := nodup_disj_mid hdisj (L₁ := [z₂, z₁, w 0, w 1]) (L₂ := [w 2])
      (L₃ := [y₀, y₁, v₁, v₂, v₃, v₄])
      (by simp [hz₁₂.symm, (hzne 0).2.symm, (hzne 1).2.symm, (hzne 0).1.symm,
        (hzne 1).1.symm, hinj.ne (by decide : (0 : Fin 5) ≠ 1)])
      (List.nodup_singleton _) hndV
      (fun x hx ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (fun z hz ↦ by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hyV _ (by simp)
        · exact hyV _ (by simp)
        all_goals exact (mem_sdiff.mp (hmemV _ (by simp))).1)
      (fun _ hy ↦ List.mem_singleton.mp hy ▸ hw2_notU)
      (fun _ hy ↦ List.mem_singleton.mp hy ▸ hw2_notV)
    have he1_mid : ({w 2, y₀, y₁} : Finset V) = {w 2, w 3, w 4} :=
      congrArg (insert (w 2)) hy_set
    exact not_p5_of_list hnp5 [z₂, z₁, w 0, w 1, w 2, y₀, y₁, v₁, v₂, v₃, v₄] rfl hnd_all
      hfL he0G (he1_mid ▸ he1G) hg₁ hg₂

/-- If a path `w` of length `k ≥ 2` in a `P_5`-free linear `3`-graph `G` connects disjoint
subsets `U_set, V_set` with connected restrictions, then either one restriction is a loose star or
`k = 2` with center pairs at both endpoint intersections. -/
theorem connectsSubsets_length_ge_two_centers [Finite V] [DecidableEq V]
    {G : UniformHypergraph 3 V} (hlin : G.IsLinear) (hnp5 : ¬ (loosePath 3 5).Embeds G)
    {U_set V_set W_set : Finset V} {k : ℕ} {w : Fin (2 * k + 1) → V} (hk : 2 ≤ k)
    (hconnU : (G.restrict U_set).toHypergraph.IsConnected)
    (hconnV : (G.restrict V_set).toHypergraph.IsConnected)
    (hc : ConnectsSubsets G U_set V_set W_set k w) :
    IsStarSubgraph (G.restrict U_set) ∨ IsStarSubgraph (G.restrict V_set) ∨
      (k = 2 ∧
        #(({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Finset V) ∩ U_set) = 2 ∧
        IsCenterPair (G.restrict U_set)
          ((({w ⟨0, by omega⟩, w ⟨1, by omega⟩, w ⟨2, by omega⟩} : Finset V) ∩ U_set).subtype
            (· ∈ U_set)) ∧
        #(({w ⟨2 * k - 2, by omega⟩, w ⟨2 * k - 1, by omega⟩,
          w ⟨2 * k, by omega⟩} : Finset V) ∩ V_set) = 2 ∧
        IsCenterPair (G.restrict V_set)
          ((({w ⟨2 * k - 2, by omega⟩, w ⟨2 * k - 1, by omega⟩,
            w ⟨2 * k, by omega⟩} : Finset V) ∩ V_set).subtype (· ∈ V_set))) := by
  by_cases hsU : IsStarSubgraph (G.restrict U_set); · exact Or.inl hsU
  by_cases hsV : IsStarSubgraph (G.restrict V_set); · exact Or.inr (Or.inl hsV)
  exact Or.inr (Or.inr (connectsSubsets_length_ge_two_of_not_isCenter hlin hnp5 hk
    hconnU hconnV hc
    (fun t ht hc' ↦ hsU ((isStarSubgraph_iff_exists_isCenter (hlin.restrict U_set) hconnU).mpr
      ⟨⟨w t, ht⟩, (isCenter_restrict_iff_induce ht).mpr hc'⟩))
    (fun t ht hc' ↦ hsV ((isStarSubgraph_iff_exists_isCenter (hlin.restrict V_set) hconnV).mpr
      ⟨⟨w t, ht⟩, (isCenter_restrict_iff_induce ht).mpr hc'⟩))))

end Lemma36

end Papers.arxiv_2601_19068
