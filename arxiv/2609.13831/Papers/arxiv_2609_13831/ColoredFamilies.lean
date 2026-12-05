module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, "A Bound Below 2.8 for Tuza's
   Conjecture", arXiv:2609.13831, https://arxiv.org/abs/2609.13831. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13831.Defs

import Mathlib.Tactic.Linarith

/-!
# Colored Triangle Families and Book Covering Lemmas (Section 2)

This module formalizes Section 2 of Sichen Wang, *A Bound Below 2.8 for Tuza's Conjecture*
(`arXiv:2609.13831`):
* `lemma_unique` (`\label{lem:unique}`, Lemma 2.1): exchange property forcing a red edge `s(u, v)`
  to be private in `ℱ_P`.
* `lemma_books_avoiding` and `lemma_books` (`\label{lem:books}`, Lemma 2.2): structure of
  triangles avoiding the book core and the book transversal bound `∑ B ∈ ℬ, (4 - #B.pages)`.
* `lemma_colored_first_bound`, `lemma_colored_second_bound`, `lemma_colored_bound_nat`,
  `lemma_colored_refined_nat`, and `lemma_colored` (`\label{lem:colored}`, Lemma 2.3):
  `τ(ℱ(H)) ≤ (8/3) p - (2/3) u` and
  `τ(ℱ(H)) ≤ (9/4) p + (3/2) q - (1/4) u`.
-/

public section

namespace Papers.arxiv_2609_13831

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

/-! ### Helper lemmas for three-vertex triangles -/

private lemma triple_ne_of_card_three {u v x : V} (hc : #({u, v, x} : Finset V) = 3) :
    u ≠ v ∧ u ≠ x ∧ v ≠ x := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h
    have heq : ({u, u, x} : Finset V) = {u, x} := by ext z; simp
    rw [heq] at hc
    have hle : #({u, x} : Finset V) ≤ 2 := card_le_two
    omega
  · intro h; subst h
    have heq : ({u, v, u} : Finset V) = {u, v} := by ext z; simp [or_comm]
    rw [heq] at hc
    have hle : #({u, v} : Finset V) ≤ 2 := card_le_two
    omega
  · intro h; subst h
    have heq : ({u, v, v} : Finset V) = {u, v} := by ext z; simp
    rw [heq] at hc
    have hle : #({u, v} : Finset V) ≤ 2 := card_le_two
    omega

private lemma not_mem_red_of_other_edge {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {t : Finset V} (ht : t ∈ coloredTriangles H R)
    {e₁ e₂ : Sym2 V} (he₁t : e₁ ∈ triEdges t) (he₁R : e₁ ∈ R)
    (he₂t : e₂ ∈ triEdges t) (hne : e₂ ≠ e₁) : e₂ ∉ R := by
  intro he₂R
  obtain ⟨e, _, huniq⟩ := exists_unique_red_edge ht
  exact hne ((huniq e₂ ⟨he₂t, he₂R⟩).trans (huniq e₁ ⟨he₁t, he₁R⟩).symm)

/-! ### Lemma 2.1: Exchange property -/

/-- **Lemma 2.1**: Let `P` be a maximum packing in `ℱ(H)`, let
`{u, v, x} ∈ P` have red edge `s(u, v)`, and let `{u, v, y} ∈ ℱ_P`. If `s(x, y)` is a red edge
of `H` outside `R(P)`, then `s(u, v)` is private in `ℱ_P`. -/
theorem lemma_unique {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    {u v x y : V}
    (huvx : ({u, v, x} : Finset V) ∈ P)
    (huv_red : s(u, v) ∈ R)
    (huvy : ({u, v, y} : Finset V) ∈ survivingTriangles H R P)
    (hxy_adj : H.Adj x y)
    (hxy_red : s(x, y) ∈ R)
    (hxy_not_RP : s(x, y) ∉ redEdges P R) :
    IsPrivateEdge (survivingTriangles H R P) s(u, v) := by
  have huvx_F : ({u, v, x} : Finset V) ∈ coloredTriangles H R := hP.packing.subset huvx
  have huvy_F : ({u, v, y} : Finset V) ∈ coloredTriangles H R :=
    (mem_survivingTriangles_iff.mp huvy).1
  have huvy_disj : Disjoint (triEdges ({u, v, y} : Finset V)) (blueEdges P R) :=
    (mem_survivingTriangles_iff.mp huvy).2
  obtain ⟨huv, hux, hvx⟩ := triple_ne_of_card_three (mem_coloredTriangles_iff.mp huvx_F).1.card_eq
  obtain ⟨_, huy, hvy⟩ := triple_ne_of_card_three (mem_coloredTriangles_iff.mp huvy_F).1.card_eq
  have hxy : x ≠ y := hxy_adj.ne
  have huv_e : s(u, v) ∈ triEdges ({u, v, x} : Finset V) :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩
  have hux_e : s(u, x) ∈ triEdges ({u, v, x} : Finset V) :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux⟩
  have huy_e : s(u, y) ∈ triEdges ({u, v, y} : Finset V) :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huy⟩
  have huv_ey : s(u, v) ∈ triEdges ({u, v, y} : Finset V) :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩
  have hux_notR : s(u, x) ∉ R :=
    not_mem_red_of_other_edge huvx_F huv_e huv_red hux_e (by simp [hvx.symm, hux.symm])
  have huy_notR : s(u, y) ∉ R :=
    not_mem_red_of_other_edge huvy_F huv_ey huv_red huy_e (by simp [hvy.symm, huy.symm])
  have hux_BP : s(u, x) ∈ blueEdges P R :=
    mem_blueEdges_iff.mpr ⟨⟨{u, v, x}, huvx, hux_e⟩, hux_notR⟩
  have huy_notBP : s(u, y) ∉ blueEdges P R := Finset.disjoint_left.mp huvy_disj huy_e
  rw [isPrivateEdge_iff]
  refine ⟨{u, v, y}, ⟨huvy, huv_ey⟩, fun t ⟨ht_surv, huv_t⟩ => ?_⟩
  have ht_F : t ∈ coloredTriangles H R := (mem_survivingTriangles_iff.mp ht_surv).1
  have ht_disj : Disjoint (triEdges t) (blueEdges P R) :=
    (mem_survivingTriangles_iff.mp ht_surv).2
  obtain ⟨z, hzu, hzv, rfl⟩ :=
    exists_third_vertex (mem_coloredTriangles_iff.mp ht_F).1.card_eq huv_t
  by_contra hne_t
  have hzy : z ≠ y := fun h => hne_t (by subst h; rfl)
  have huz_e : s(u, z) ∈ triEdges ({u, v, z} : Finset V) :=
    mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hzu.symm⟩
  have hzx : z ≠ x := by
    intro h; subst h
    exact Finset.disjoint_left.mp ht_disj huz_e hux_BP
  -- Construct triangle `uxy ∈ ℱ(H)`
  have hux_adj : H.Adj u x := (mem_coloredTriangles_iff.mp huvx_F).1.isClique
    (by simp) (by simp) hux
  have huy_adj : H.Adj u y := (mem_coloredTriangles_iff.mp huvy_F).1.isClique
    (by simp) (by simp) huy
  have huxy_cl : H.IsNClique 3 ({u, x, y} : Finset V) := isNClique_triple hux_adj huy_adj hxy_adj
  have huxy_F : ({u, x, y} : Finset V) ∈ coloredTriangles H R := by
    rw [mem_coloredTriangles_iff]
    refine ⟨huxy_cl, ?_⟩
    rw [triEdges_triple hux huy hxy]
    have h1 : ({s(u, x), s(u, y), s(x, y)} : Finset (Sym2 V)) ∩ R = {s(x, y)} := by
      ext e
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, heR⟩
        · exact absurd heR hux_notR
        · exact absurd heR huy_notR
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hxy_red⟩
    rw [h1, card_singleton]
  -- Check `uxy` is edge-disjoint from `P \ {uvx}`
  have huxy_disj_P : ∀ s ∈ P.erase {u, v, x},
      Disjoint (triEdges ({u, x, y} : Finset V)) (triEdges s) := by
    intro s hs
    obtain ⟨hs_ne, hsP⟩ := Finset.mem_erase.mp hs
    rw [Finset.disjoint_left]
    intro e he_uxy he_s
    rw [triEdges_triple hux huy hxy] at he_uxy
    simp only [mem_insert, mem_singleton] at he_uxy
    rcases he_uxy with rfl | rfl | rfl
    · exact hs_ne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint hsP huvx he_s hux_e)
    · exact huy_notBP (mem_blueEdges_iff.mpr ⟨⟨s, hsP, he_s⟩, huy_notR⟩)
    · exact hxy_not_RP (mem_redEdges_iff.mpr ⟨⟨s, hsP, he_s⟩, hxy_red⟩)
  -- Check `uvz` is edge-disjoint from `P \ {uvx}`
  have huvz_disj_P : ∀ s ∈ P.erase {u, v, x},
      Disjoint (triEdges ({u, v, z} : Finset V)) (triEdges s) := by
    intro s hs
    obtain ⟨hs_ne, hsP⟩ := Finset.mem_erase.mp hs
    rw [Finset.disjoint_left]
    intro e he_uvz he_s
    rw [triEdges_triple huv hzu.symm hzv.symm] at he_uvz
    simp only [mem_insert, mem_singleton] at he_uvz
    rcases he_uvz with rfl | rfl | rfl
    · exact hs_ne (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint hsP huvx he_s huv_e)
    · have huz_notR : s(u, z) ∉ R :=
        not_mem_red_of_other_edge ht_F huv_t huv_red huz_e (by simp [hzv, hzu])
      exact Finset.disjoint_left.mp ht_disj huz_e
        (mem_blueEdges_iff.mpr ⟨⟨s, hsP, he_s⟩, huz_notR⟩)
    · have hvz_e : s(v, z) ∈ triEdges ({u, v, z} : Finset V) :=
        mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hzv.symm⟩
      have hvz_notR : s(v, z) ∉ R :=
        not_mem_red_of_other_edge ht_F huv_t huv_red hvz_e (by simp [hzu, hzv])
      exact Finset.disjoint_left.mp ht_disj hvz_e
        (mem_blueEdges_iff.mpr ⟨⟨s, hsP, he_s⟩, hvz_notR⟩)
  -- Check `uxy` and `uvz` are edge-disjoint (their intersection is `{u}`)
  have huxy_disj_uvz : Disjoint (triEdges ({u, x, y} : Finset V))
      (triEdges ({u, v, z} : Finset V)) := by
    rw [disjoint_triEdges_iff_card_inter_le_one]
    have hsub : ({u, x, y} : Finset V) ∩ {u, v, z} ⊆ {u} := by
      intro w hw
      simp only [mem_inter, mem_insert, mem_singleton] at hw ⊢
      rcases hw with ⟨hw1, hw2⟩
      rcases hw1 with rfl | rfl | rfl
      · rfl
      · rcases hw2 with h | h | h
        · exact absurd h.symm hux
        · exact absurd h.symm hvx
        · exact absurd h.symm hzx
      · rcases hw2 with h | h | h
        · exact absurd h.symm huy
        · exact absurd h.symm hvy
        · exact absurd h.symm hzy
    exact (Finset.card_le_card hsub).trans (by simp)
  -- Form strictly larger packing `P' = insert {u, x, y} (insert {u, v, z} (P.erase {u, v, x}))`
  let P' : Finset (Finset V) := insert {u, x, y} (insert {u, v, z} (P.erase {u, v, x}))
  have huxy_not_uvz : ({u, x, y} : Finset V) ≠ {u, v, z} := by
    intro h
    have hv_mem : v ∈ ({u, x, y} : Finset V) := h ▸ by simp
    simp only [mem_insert, mem_singleton] at hv_mem
    rcases hv_mem with hv | hv | hv
    · exact huv hv.symm
    · exact hvx hv
    · exact hvy hv
  have huxy_not_erase : ({u, x, y} : Finset V) ∉ P.erase {u, v, x} := fun hmem => by
    have hdisj := huxy_disj_P _ hmem
    have he : s(u, x) ∈ triEdges ({u, x, y} : Finset V) :=
      mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux⟩
    exact Finset.disjoint_left.mp hdisj he he
  have huvz_not_erase : ({u, v, z} : Finset V) ∉ P.erase {u, v, x} := fun hmem =>
    not_mem_survivingTriangles_of_mem hP.packing (Finset.mem_of_mem_erase hmem) ht_surv
  have hP'_pack : IsFamilyPacking H (coloredTriangles H R) P' := by
    apply IsFamilyPacking.mk
    · intro s hs
      simp only [P', mem_insert] at hs
      rcases hs with rfl | rfl | hs
      · exact huxy_F
      · exact ht_F
      · exact hP.packing.subset (Finset.mem_of_mem_erase hs)
    · rw [isEdgeDisjointTriangleFamily_def]
      refine ⟨fun s hs => ?_, fun s hs t ht hne => ?_⟩
      · simp only [P', mem_insert] at hs
        rcases hs with rfl | rfl | hs
        · exact huxy_cl
        · exact (mem_coloredTriangles_iff.mp ht_F).1
        · exact hP.packing.isEdgeDisjoint.isNClique (Finset.mem_of_mem_erase hs)
      · simp only [P', mem_coe, mem_insert] at hs ht
        rcases hs with rfl | rfl | hs <;> rcases ht with rfl | rfl | ht
        · exact absurd rfl hne
        · exact disjoint_triEdges_iff_card_inter_le_one.mp huxy_disj_uvz
        · exact disjoint_triEdges_iff_card_inter_le_one.mp (huxy_disj_P _ ht)
        · exact disjoint_triEdges_iff_card_inter_le_one.mp huxy_disj_uvz.symm
        · exact absurd rfl hne
        · exact disjoint_triEdges_iff_card_inter_le_one.mp (huvz_disj_P _ ht)
        · exact disjoint_triEdges_iff_card_inter_le_one.mp (huxy_disj_P _ hs).symm
        · exact disjoint_triEdges_iff_card_inter_le_one.mp (huvz_disj_P _ hs).symm
        · exact hP.packing.isEdgeDisjoint.card_inter_le_one
            (Finset.mem_of_mem_erase hs) (Finset.mem_of_mem_erase ht) hne
  have hcard : #P' = #P + 1 := by
    have h1 : ({u, x, y} : Finset V) ∉ insert ({u, v, z} : Finset V) (P.erase {u, v, x}) := by
      simp [huxy_not_uvz, huxy_not_erase]
    rw [show P' = insert {u, x, y} (insert {u, v, z} (P.erase {u, v, x})) from rfl,
      Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem huvz_not_erase,
      Finset.card_erase_of_mem huvx]
    have hpos : 1 ≤ #P := Finset.card_pos.mpr ⟨{u, v, x}, huvx⟩
    omega
  have hle := hP.card_le hP'_pack
  omega

/-! ### Lemma 2.2: Book covering lemma -/

/-- **Lemma 2.2, Part 1**: Let `ℬ` be a set of valid books in `G` with at
most 3 pages each, and let `𝒯` be a family of triangles such that every selection of one page per
book is a maximal packing in `𝒯`. Then every member `T ∈ 𝒯` avoiding `bookCore ℬ` has the form
`{u, x, y}` or `{v, x, y}` for some two-page book `B ∈ ℬ` with spine `s(u, v)` and pages
`{{u, v, x}, {u, v, y}}`. -/
theorem lemma_books_avoiding {G : SimpleGraph V}
    {ℬ : Finset (Book V)} {𝒯 : Finset (Finset V)}
    (hvalid : ∀ B ∈ ℬ, B.IsValid G)
    (hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3)
    (h𝒯 : ∀ t ∈ 𝒯, G.IsNClique 3 t)
    (hmax : ∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking G 𝒯 (ℬ.image f))
    {T : Finset V} (hT : T ∈ 𝒯) (havoid : Disjoint (triEdges T) (bookCore ℬ)) :
    ∃ B ∈ ℬ, ∃ u v x y : V,
      #B.pages = 2 ∧ B.spine = s(u, v) ∧ B.pages = {{u, v, x}, {u, v, y}} ∧
      (T = {u, x, y} ∨ T = {v, x, y}) := by
  classical
  -- Step 1: `T` must meet every page of some book `B ∈ ℬ`.
  have hex_B : ∃ B ∈ ℬ, ∀ p ∈ B.pages, ¬ Disjoint (triEdges T) (triEdges p) := by
    by_contra hall
    push Not at hall
    let f : Book V → Finset V := fun B =>
      if hB : B ∈ ℬ then (hall B hB).choose else ∅
    have hf_mem : ∀ B ∈ ℬ, f B ∈ B.pages := fun B hB => by
      simp only [f, hB, ↓reduceDIte]
      exact (hall B hB).choose_spec.1
    have hf_disj : ∀ B ∈ ℬ, Disjoint (triEdges T) (triEdges (f B)) := fun B hB => by
      simp only [f, hB, ↓reduceDIte]
      exact (hall B hB).choose_spec.2
    have hpack := hmax f hf_mem
    obtain ⟨e, heT, heP⟩ := hpack.exists_mem_packingEdges h𝒯 hT
    obtain ⟨p, hp, hep⟩ := mem_packingEdges_iff.mp heP
    obtain ⟨B, hBℬ, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.disjoint_left.mp (hf_disj B hBℬ) heT hep
  obtain ⟨B, hBℬ, hmeet⟩ := hex_B
  have hBv : B.IsValid G := hvalid B hBℬ
  -- Step 2: `B` cannot be a 1-page book because all its edges lie in `bookCore ℬ`.
  have hne1 : #B.pages ≠ 1 := by
    intro h1
    obtain ⟨p, hp⟩ := hBv.nonempty
    have hnd := hmeet p hp
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heT, hep⟩ := hnd
    exact Finset.disjoint_left.mp havoid heT
      (mem_bookCore_of_card_one hBℬ h1 (Book.mem_support_iff.mpr ⟨p, hp, hep⟩))
  -- Step 3: `T` avoids the spine `s(u, v)` of `B`, so every page `p = {u, v, z}` has `z ∈ T`
  -- and at least one of `u, v` lies in `T`.
  have hsp_not_T : B.spine ∉ triEdges T :=
    fun h => Finset.disjoint_left.mp havoid h (spine_mem_bookCore hBℬ hBv)
  obtain ⟨u, v, huv_eq⟩ : ∃ u v : V, B.spine = s(u, v) := by
    induction h : B.spine using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  have hsp_edge : s(u, v) ∈ G.edgeSet := huv_eq ▸ Book.spine_mem_edgeSet hBv
  have huv_ne : u ≠ v := (G.mem_edgeSet.mp hsp_edge).ne
  have hthird : ∀ p ∈ B.pages, ∃ z : V, z ≠ u ∧ z ≠ v ∧ p = {u, v, z} ∧
      z ∈ T ∧ (u ∈ T ∨ v ∈ T) := by
    intro p hp
    have hp_cl := hBv.isNClique hp
    have hp_sp : s(u, v) ∈ triEdges p := huv_eq ▸ hBv.spine_mem_triEdges hp
    obtain ⟨z, hzu, hzv, hp_eq⟩ := exists_third_vertex hp_cl.card_eq hp_sp
    have hnd := hmeet p hp
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨e, heT, hep⟩ := hnd
    rw [hp_eq, triEdges_triple huv_ne hzu.symm hzv.symm] at hep
    simp only [mem_insert, mem_singleton] at hep
    rcases hep with rfl | rfl | rfl
    · exact absurd (huv_eq.symm ▸ heT) hsp_not_T
    · obtain ⟨huT, hzT, _⟩ := mk_mem_triEdges_iff.mp heT
      exact ⟨z, hzu, hzv, hp_eq, hzT, Or.inl huT⟩
    · obtain ⟨hvT, hzT, _⟩ := mk_mem_triEdges_iff.mp heT
      exact ⟨z, hzu, hzv, hp_eq, hzT, Or.inr hvT⟩
  have hT_card : #T = 3 := (h𝒯 T hT).card_eq
  obtain ⟨p₀, hp₀⟩ := hBv.nonempty
  obtain ⟨_, _, _, _, _, huv_in_T⟩ := hthird p₀ hp₀
  have hcard_sdiff : #(T \ {u, v}) ≤ 2 := by
    rcases huv_in_T with huT | hvT
    · have hsub : T \ {u, v} ⊆ T.erase u := by
        intro w hw
        obtain ⟨hwT, hwuv⟩ := mem_sdiff.mp hw
        exact mem_erase.mpr ⟨fun h => hwuv (by simp [h]), hwT⟩
      calc #(T \ {u, v}) ≤ #(T.erase u) := Finset.card_le_card hsub
        _ = 2 := by rw [card_erase_of_mem huT, hT_card]
    · have hsub : T \ {u, v} ⊆ T.erase v := by
        intro w hw
        obtain ⟨hwT, hwuv⟩ := mem_sdiff.mp hw
        exact mem_erase.mpr ⟨fun h => hwuv (by simp [h]), hwT⟩
      calc #(T \ {u, v}) ≤ #(T.erase v) := Finset.card_le_card hsub
        _ = 2 := by rw [card_erase_of_mem hvT, hT_card]
  have hcard_le2 : #B.pages ≤ 2 := by
    have hinj : #B.pages ≤ #(T \ {u, v}) := by
      let g : Finset V → V := fun p =>
        if hp : p ∈ B.pages then (hthird p hp).choose else u
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp
        have hp' : p ∈ B.pages := Finset.mem_coe.mp hp
        have hgp := (hthird p hp').choose_spec
        simp only [g, hp', ↓reduceDIte]
        exact mem_sdiff.mpr ⟨hgp.2.2.2.1, by simp [hgp.1, hgp.2.1]⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁ ∈ B.pages := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ B.pages := Finset.mem_coe.mp hp₂
        have hg₁ := (hthird p₁ hp₁').choose_spec
        have hg₂ := (hthird p₂ hp₂').choose_spec
        simp only [g, hp₁', hp₂', ↓reduceDIte] at heq
        rw [hg₁.2.2.1, hg₂.2.2.1, heq]
    omega
  have hpos : 1 ≤ #B.pages := Finset.card_pos.mpr hBv.nonempty
  have hle3' := hle3 B hBℬ
  have hcard2 : #B.pages = 2 := by omega
  obtain ⟨p₁, p₂, hp₁p₂, hpages_eq⟩ := Finset.card_eq_two.mp hcard2
  have hp₁_mem : p₁ ∈ B.pages := hpages_eq ▸ by simp
  have hp₂_mem : p₂ ∈ B.pages := hpages_eq ▸ by simp
  obtain ⟨x, hxu, hxv, hp₁_eq, hxT, _⟩ := hthird p₁ hp₁_mem
  obtain ⟨y, hyu, hyv, hp₂_eq, hyT, _⟩ := hthird p₂ hp₂_mem
  have hxy : x ≠ y := fun h => hp₁p₂ (by rw [hp₁_eq, hp₂_eq, h])
  refine ⟨B, hBℬ, u, v, x, y, hcard2, huv_eq, by rw [hpages_eq, hp₁_eq, hp₂_eq], ?_⟩
  rcases huv_in_T with huT | hvT
  · left
    have hsub : ({u, x, y} : Finset V) ⊆ T := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard_uxy : #({u, x, y} : Finset V) = 3 := by
      refine Finset.card_eq_three.mpr ⟨u, x, y, hxu.symm, hyu.symm, hxy, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · right
    have hsub : ({v, x, y} : Finset V) ⊆ T := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard_vxy : #({v, x, y} : Finset V) = 3 := by
      refine Finset.card_eq_three.mpr ⟨v, x, y, hxv.symm, hyv.symm, hxy, rfl⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Any finset of edges each of which is the opposite edge of some valid book in `ℬ₂` has
cardinality at most `#ℬ₂`. -/
theorem card_opposite_edges_le {G : SimpleGraph V} {ℬ₂ : Finset (Book V)}
    (hvalid : ∀ B ∈ ℬ₂, B.IsValid G) {Eopp : Finset (Sym2 V)}
    (hEopp : ∀ e ∈ Eopp, ∃ B ∈ ℬ₂, B.IsOppositeEdge G e) :
    #Eopp ≤ #ℬ₂ := by
  classical
  let f : Sym2 V → Book V := fun e =>
    if he : e ∈ Eopp then (hEopp e he).choose else ⟨e, ∅⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    have he' : e ∈ Eopp := Finset.mem_coe.mp he
    simp only [f, he', ↓reduceDIte]
    exact (hEopp e he').choose_spec.1
  · intro e₁ he₁ e₂ he₂ heq
    have he₁' : e₁ ∈ Eopp := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ Eopp := Finset.mem_coe.mp he₂
    have h1 := (hEopp e₁ he₁').choose_spec
    have h2 := (hEopp e₂ he₂').choose_spec
    simp only [f, he₁', he₂', ↓reduceDIte] at heq
    rw [← heq] at h2
    exact Book.isOppositeEdge_unique (hvalid _ h1.1) h1.2 h2.2

/-- Cardinality of `bookCore ℬ` when books in `ℬ` are valid and have pairwise disjoint supports:
each 1-page book contributes 3 edges and each multi-page book contributes 1 edge. -/
theorem card_bookCore {G : SimpleGraph V} {ℬ : Finset (Book V)}
    (hvalid : ∀ B ∈ ℬ, B.IsValid G)
    (hdisj : (ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support) :
    #(bookCore ℬ) = ∑ B ∈ ℬ, if #B.pages = 1 then 3 else 1 := by
  rw [bookCore_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun B hB => ?_
    split_ifs with h1
    · obtain ⟨t, ht⟩ := Finset.card_eq_one.mp h1
      have hsup : B.support = triEdges t := by
        rw [Book.support_def, packingEdges_def, ht, Finset.singleton_biUnion]
      rw [hsup]
      have ht_mem : t ∈ B.pages := by rw [ht]; exact mem_singleton_self t
      exact card_triEdges_of_card_three ((hvalid B hB).isNClique ht_mem).card_eq
    · simp
  · intro B₁ hB₁ B₂ hB₂ hne
    have hd := hdisj hB₁ hB₂ hne
    have hsub₁ : (if #B₁.pages = 1 then B₁.support else {B₁.spine}) ⊆ B₁.support := by
      split_ifs
      · exact Subset.rfl
      · exact Finset.singleton_subset_iff.mpr (Book.spine_mem_support (hvalid B₁ hB₁))
    have hsub₂ : (if #B₂.pages = 1 then B₂.support else {B₂.spine}) ⊆ B₂.support := by
      split_ifs
      · exact Subset.rfl
      · exact Finset.singleton_subset_iff.mpr (Book.spine_mem_support (hvalid B₂ hB₂))
    exact hd.mono hsub₁ hsub₂

/-- **Lemma 2.2, Part 2**: Under the hypotheses of Lemma 2.2, `bookCore ℬ`
together with the opposite edges of the two-page books forms a transversal of `𝒯` of size at most
`∑ B ∈ ℬ, (4 - #B.pages)`. -/
theorem lemma_books {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {ℬ : Finset (Book V)} {𝒯 : Finset (Finset V)}
    (hvalid : ∀ B ∈ ℬ, B.IsValid G)
    (hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3)
    (hdisj : (ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support)
    (h𝒯 : ∀ t ∈ 𝒯, G.IsNClique 3 t)
    (hmax : ∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking G 𝒯 (ℬ.image f)) :
    familyTransversalNumber G 𝒯 ≤ ∑ B ∈ ℬ, (4 - #B.pages) := by
  classical
  let ℬ₂ := ℬ.filter (fun B => #B.pages = 2)
  let Eopp := G.edgeFinset.filter (fun e => ∃ B ∈ ℬ₂, B.IsOppositeEdge G e)
  let E' := bookCore ℬ ∪ Eopp
  have htrans : IsFamilyTransversal G 𝒯 E' := by
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heC | heO
      · exact mem_edgeSet_of_mem_bookCore hvalid heC
      · exact mem_edgeFinset.mp (Finset.mem_filter.mp heO).1
    · intro T hT
      by_cases hhit : ¬ Disjoint (triEdges T) (bookCore ℬ)
      · rw [Finset.not_disjoint_iff] at hhit
        obtain ⟨e, heT, heC⟩ := hhit
        exact ⟨e, Finset.mem_union_left _ heC, heT⟩
      · push Not at hhit
        obtain ⟨B, hBℬ, u, v, x, y, h2, hsp, hpg, hT_eq⟩ :=
          lemma_books_avoiding hvalid hle3 h𝒯 hmax hT hhit
        have hT_cl := h𝒯 T hT
        have hxy_in_T : s(x, y) ∈ triEdges T := by
          rcases hT_eq with rfl | rfl
          · obtain ⟨_, _, hxy⟩ := triple_ne_of_card_three hT_cl.card_eq
            exact mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxy⟩
          · obtain ⟨_, _, hxy⟩ := triple_ne_of_card_three hT_cl.card_eq
            exact mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxy⟩
        have hxy_edge : s(x, y) ∈ G.edgeSet := mem_edgeSet_of_mem_triEdges hT_cl hxy_in_T
        have hB2 : B ∈ ℬ₂ := Finset.mem_filter.mpr ⟨hBℬ, h2⟩
        have hopp : B.IsOppositeEdge G s(x, y) :=
          Book.isOppositeEdge_def.mpr ⟨h2, hxy_edge, u, v, x, y, hsp, rfl, hpg⟩
        have hmem_opp : s(x, y) ∈ Eopp :=
          Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy_edge, B, hB2, hopp⟩
        exact ⟨s(x, y), Finset.mem_union_right _ hmem_opp, hxy_in_T⟩
  have hEopp_le : #Eopp ≤ #ℬ₂ :=
    card_opposite_edges_le (fun B hB => hvalid B (Finset.mem_filter.mp hB).1)
      (fun e he => (Finset.mem_filter.mp he).2)
  have hcore_card : #(bookCore ℬ) = ∑ B ∈ ℬ, if #B.pages = 1 then 3 else 1 :=
    card_bookCore hvalid hdisj
  have hℬ₂_eq : #ℬ₂ = ∑ B ∈ ℬ, if #B.pages = 2 then 1 else 0 := by
    simp [ℬ₂, Finset.card_filter]
  have hsum_le : (∑ B ∈ ℬ, if #B.pages = 1 then 3 else 1) +
      (∑ B ∈ ℬ, if #B.pages = 2 then 1 else 0) ≤ ∑ B ∈ ℬ, (4 - #B.pages) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B hB => ?_
    have hpos : 1 ≤ #B.pages := Finset.card_pos.mpr (hvalid B hB).nonempty
    have hle := hle3 B hB
    split_ifs <;> omega
  calc
    familyTransversalNumber G 𝒯 ≤ #E' := htrans.familyTransversalNumber_le
    _ ≤ #(bookCore ℬ) + #Eopp := Finset.card_union_le _ _
    _ ≤ (∑ B ∈ ℬ, if #B.pages = 1 then 3 else 1) + #ℬ₂ := by omega
    _ ≤ ∑ B ∈ ℬ, (4 - #B.pages) := by rw [hℬ₂_eq]; exact hsum_le

/-! ### Pairing books from two colored packings `P` and `Q` -/

/-- Given a maximum packing `P` in `ℱ(H)` and a packing `Q` in `𝒮 ⊆ ℱ_P`, pair each member
of `Q` with the unique member of `P` sharing its red edge, forming `#P` books (`#Q` two-page
books and `#P - #Q` one-page books). Section 3 reuses this construction for `(B*, Q)`. -/
def pairedBooks (R : Finset (Sym2 V)) (P Q : Finset (Finset V)) : Finset (Book V) :=
  (redEdges P R).image fun e =>
    ⟨e, (P ∪ Q).filter (fun t => e ∈ triEdges t)⟩

/-- Unfolding lemma for `pairedBooks`. -/
theorem pairedBooks_def (R : Finset (Sym2 V)) (P Q : Finset (Finset V)) :
    pairedBooks R P Q =
      (redEdges P R).image fun e => ⟨e, (P ∪ Q).filter (fun t => e ∈ triEdges t)⟩ := by rfl

/-- Core structural properties of `pairedBooks R P Q` when `P` is a maximum packing in `ℱ(H)`
and `Q` is a packing in `ℱ_P`:
* every book is valid in `H` with 1 or 2 pages;
* books have pairwise edge-disjoint supports;
* `#(pairedBooks R P Q) = #P`, with `#Q` two-page books and `#P - #Q` one-page books;
* every selection of one page per book is a packing in `ℱ(H)` of size `#P`, hence maximal. -/
theorem pairedBooks_props {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P Q : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    (hQ : IsFamilyPacking H (survivingTriangles H R P) Q) :
    let ℬ := pairedBooks R P Q
    (∀ B ∈ ℬ, B.IsValid H) ∧
    (∀ B ∈ ℬ, #B.pages ≤ 2) ∧
    ((ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support) ∧
    #ℬ = #P ∧
    #(ℬ.filter (fun B => #B.pages = 2)) = #Q ∧
    (∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking H (coloredTriangles H R) (ℬ.image f)) := by
  classical
  set ℬ := pairedBooks R P Q
  have hP_uniq : ∀ e ∈ redEdges P R, ∃! s, s ∈ P ∧ e ∈ triEdges s := by
    intro e he
    obtain ⟨⟨s, hsP, hes⟩, _⟩ := mem_redEdges_iff.mp he
    exact ⟨s, ⟨hsP, hes⟩, fun s' ⟨hs'P, hes'⟩ =>
      eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint hs'P hsP hes' hes⟩
  have hQ_sub_F : Q ⊆ coloredTriangles H R :=
    hQ.subset.trans (survivingTriangles_subset R P)
  have hPQ_disj : Disjoint P Q :=
    Finset.disjoint_left.mpr fun s hsP hsQ =>
      not_mem_survivingTriangles_of_mem hP.packing hsP (hQ.subset hsQ)
  have hQ_red_in_RP : ∀ t ∈ Q, ∀ e ∈ triEdges t, e ∈ R → e ∈ redEdges P R :=
    fun t ht e het heR => red_edge_mem_redEdges_of_mem_surviving hP (hQ.subset ht) het heR
  have hbook_pages : ∀ e ∈ redEdges P R,
      ∃ s ∈ P, e ∈ triEdges s ∧
        ((P ∪ Q).filter (fun t => e ∈ triEdges t) = {s} ∨
          ∃ t ∈ Q, e ∈ triEdges t ∧ (P ∪ Q).filter (fun r => e ∈ triEdges r) = {s, t}) := by
    intro e he
    obtain ⟨s, ⟨hsP, hes⟩, huniqP⟩ := hP_uniq e he
    refine ⟨s, hsP, hes, ?_⟩
    by_cases hexQ : ∃ t ∈ Q, e ∈ triEdges t
    · right
      obtain ⟨t, htQ, het⟩ := hexQ
      refine ⟨t, htQ, het, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hrP | hrQ, her⟩
        · exact Or.inl (huniqP r ⟨hrP, her⟩)
        · exact Or.inr (eq_of_mem_triEdges_of_packing hQ.isEdgeDisjoint hrQ htQ her het)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl hsP, hes⟩
        · exact ⟨Or.inr htQ, het⟩
    · left
      push Not at hexQ
      ext r
      simp only [Finset.mem_filter, Finset.mem_union, mem_singleton]
      constructor
      · rintro ⟨hrP | hrQ, her⟩
        · exact huniqP r ⟨hrP, her⟩
        · exact absurd her (hexQ r hrQ)
      · rintro rfl
        exact ⟨Or.inl hsP, hes⟩
  have hQ_blue_disj_P : ∀ t ∈ Q, ∀ s ∈ P, ∀ f ∈ triEdges t, f ∉ R → f ∉ triEdges s := by
    intro t htQ s hsP f hft hfR hfs
    have hdisj := (mem_survivingTriangles_iff.mp (hQ.subset htQ)).2
    exact Finset.disjoint_left.mp hdisj hft (mem_blueEdges_iff.mpr ⟨⟨s, hsP, hfs⟩, hfR⟩)
  -- (1) Validity
  have hvalid : ∀ B ∈ ℬ, B.IsValid H := by
    intro B hB
    obtain ⟨e, heRP, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨s, hsP, hes, _⟩ := hbook_pages e heRP
    apply Book.IsValid.mk ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hsP, hes⟩⟩
    intro r hr
    obtain ⟨hrPQ, her⟩ := Finset.mem_filter.mp hr
    refine ⟨?_, her⟩
    rcases Finset.mem_union.mp hrPQ with hrP | hrQ
    · exact hP.packing.isEdgeDisjoint.isNClique hrP
    · exact hQ.isEdgeDisjoint.isNClique hrQ
  -- (2) At most 2 pages
  have hle2 : ∀ B ∈ ℬ, #B.pages ≤ 2 := by
    intro B hB
    obtain ⟨e, heRP, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨s, _, _, h1 | ⟨t, _, _, h2⟩⟩ := hbook_pages e heRP
    · dsimp only
      rw [h1, card_singleton]
      omega
    · dsimp only
      rw [h2]; exact card_le_two
  -- (3) Pairwise edge-disjoint supports
  have hdisj : (ℬ : Set (Book V)).Pairwise fun B₁ B₂ => Disjoint B₁.support B₂.support := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨e₁, he₁RP, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨e₂, he₂RP, rfl⟩ := Finset.mem_image.mp hB₂
    have hene : e₁ ≠ e₂ := fun h => hne (by subst h; rfl)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨t₁, ht₁, hft₁⟩ := Book.mem_support_iff.mp hf₁
    obtain ⟨t₂, ht₂, hft₂⟩ := Book.mem_support_iff.mp hf₂
    obtain ⟨ht₁PQ, he₁t₁⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨ht₂PQ, he₂t₂⟩ := Finset.mem_filter.mp ht₂
    have ht₁F : t₁ ∈ coloredTriangles H R := by
      rcases Finset.mem_union.mp ht₁PQ with h | h
      · exact hP.packing.subset h
      · exact hQ_sub_F h
    have ht₂F : t₂ ∈ coloredTriangles H R := by
      rcases Finset.mem_union.mp ht₂PQ with h | h
      · exact hP.packing.subset h
      · exact hQ_sub_F h
    have he₁R : e₁ ∈ R := (mem_redEdges_iff.mp he₁RP).2
    have he₂R : e₂ ∈ R := (mem_redEdges_iff.mp he₂RP).2
    by_cases hfR : f ∈ R
    · obtain ⟨_, _, huniq₁⟩ := exists_unique_red_edge ht₁F
      obtain ⟨_, _, huniq₂⟩ := exists_unique_red_edge ht₂F
      have h1 : f = e₁ := (huniq₁ f ⟨hft₁, hfR⟩).trans (huniq₁ e₁ ⟨he₁t₁, he₁R⟩).symm
      have h2 : f = e₂ := (huniq₂ f ⟨hft₂, hfR⟩).trans (huniq₂ e₂ ⟨he₂t₂, he₂R⟩).symm
      exact hene (h1.symm.trans h2)
    · rcases Finset.mem_union.mp ht₁PQ with ht₁P | ht₁Q <;>
        rcases Finset.mem_union.mp ht₂PQ with ht₂P | ht₂Q
      · have hteq : t₁ = t₂ :=
          eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint ht₁P ht₂P hft₁ hft₂
        subst hteq
        obtain ⟨_, _, huniq⟩ := exists_unique_red_edge ht₁F
        exact hene ((huniq e₁ ⟨he₁t₁, he₁R⟩).trans (huniq e₂ ⟨he₂t₂, he₂R⟩).symm)
      · exact hQ_blue_disj_P t₂ ht₂Q t₁ ht₁P f hft₂ hfR hft₁
      · exact hQ_blue_disj_P t₁ ht₁Q t₂ ht₂P f hft₁ hfR hft₂
      · have hteq : t₁ = t₂ :=
          eq_of_mem_triEdges_of_packing hQ.isEdgeDisjoint ht₁Q ht₂Q hft₁ hft₂
        subst hteq
        obtain ⟨_, _, huniq⟩ := exists_unique_red_edge ht₁F
        exact hene ((huniq e₁ ⟨he₁t₁, he₁R⟩).trans (huniq e₂ ⟨he₂t₂, he₂R⟩).symm)
  -- (4) `#ℬ = #P`
  have hcard_ℬ : #ℬ = #P := by
    rw [show ℬ = (redEdges P R).image (fun e =>
      (⟨e, (P ∪ Q).filter (fun t => e ∈ triEdges t)⟩ : Book V)) from rfl,
      Finset.card_image_of_injective _ (fun e₁ e₂ h => congrArg Book.spine h),
      card_redEdges hP.packing]
  -- (5) `#(ℬ.filter (fun B => #B.pages = 2)) = #Q`
  have hcard_2 : #(ℬ.filter (fun B => #B.pages = 2)) = #Q := by
    have heq : ℬ.filter (fun B => #B.pages = 2) =
        (redEdges Q R).image
          (fun e => (⟨e, (P ∪ Q).filter (fun t => e ∈ triEdges t)⟩ : Book V)) := by
      ext B
      simp only [ℬ, pairedBooks_def, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e, heRP, rfl⟩, h2⟩
        obtain ⟨s, hsP, hes, h1 | ⟨t, htQ, het, hpg⟩⟩ := hbook_pages e heRP
        · dsimp only at h2
          rw [h1, card_singleton] at h2
          omega
        · exact ⟨e, mem_redEdges_iff.mpr ⟨⟨t, htQ, het⟩, (mem_redEdges_iff.mp heRP).2⟩, rfl⟩
      · rintro ⟨e, heRQ, rfl⟩
        obtain ⟨⟨t, htQ, het⟩, heR⟩ := mem_redEdges_iff.mp heRQ
        have heRP : e ∈ redEdges P R := hQ_red_in_RP t htQ e het heR
        refine ⟨⟨e, heRP, rfl⟩, ?_⟩
        obtain ⟨s, hsP, hes, h1 | ⟨t', ht'Q, het', hpg⟩⟩ := hbook_pages e heRP
        · have ht_in : t ∈ (P ∪ Q).filter (fun r => e ∈ triEdges r) :=
            Finset.mem_filter.mpr ⟨Finset.mem_union_right _ htQ, het⟩
          rw [h1, mem_singleton] at ht_in
          exact absurd (ht_in ▸ hsP) (Finset.disjoint_right.mp hPQ_disj htQ)
        · rw [hpg, Finset.card_pair]
          intro hst
          exact Finset.disjoint_left.mp hPQ_disj hsP (hst ▸ ht'Q)
    rw [heq, Finset.card_image_of_injective _ (fun e₁ e₂ h => congrArg Book.spine h)]
    exact card_redEdges (IsFamilyPacking.mk hQ_sub_F hQ.isEdgeDisjoint)
  -- (6) Every selection of 1 page per book is a maximal packing in `ℱ(H)`.
  have hmax : ∀ f : Book V → Finset V, (∀ B ∈ ℬ, f B ∈ B.pages) →
      IsMaximalFamilyPacking H (coloredTriangles H R) (ℬ.image f) := by
    intro f hf
    have hpack : IsFamilyPacking H (coloredTriangles H R) (ℬ.image f) := by
      apply IsFamilyPacking.mk
      · intro t ht
        obtain ⟨B, hBℬ, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hBℬ
        have hfB := hf _ hBℬ
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hfB).1 with hPmem | hQmem
        · exact hP.packing.subset hPmem
        · exact hQ_sub_F hQmem
      · rw [isEdgeDisjointTriangleFamily_def]
        refine ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ hne => ?_⟩
        · obtain ⟨B, hBℬ, rfl⟩ := Finset.mem_image.mp ht
          exact (hvalid B hBℬ).isNClique (hf B hBℬ)
        · obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
          have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
          have hd := hdisj hB₁ hB₂ hBne
          refine disjoint_triEdges_iff_card_inter_le_one.mp (hd.mono ?_ ?_)
          · intro e he; exact Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁, he⟩
          · intro e he; exact Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂, he⟩
    have hinj : Set.InjOn f ℬ := by
      intro B₁ hB₁ B₂ hB₂ heq
      by_contra hBne
      have hd := hdisj hB₁ hB₂ hBne
      have hcl := (hvalid B₁ hB₁).isNClique (hf B₁ hB₁)
      obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by rw [card_triEdges_of_card_three hcl.card_eq]; omega : 0 < #(triEdges (f B₁)))
      exact Finset.disjoint_left.mp hd
        (Book.mem_support_iff.mpr ⟨_, hf B₁ hB₁, he⟩)
        (Book.mem_support_iff.mpr ⟨_, hf B₂ hB₂, heq ▸ he⟩)
    have hcard_im : #(ℬ.image f) = #P := by
      rw [Finset.card_image_of_injOn hinj, hcard_ℬ]
    exact (isMaxFamilyPacking_of_card_eq hP hpack hcard_im).isMaximal
  exact ⟨hvalid, hle2, hdisj, hcard_ℬ, hcard_2, hmax⟩

/-! ### Lemma 2.3: The two colored bounds -/

/-- First transversal inequality in the proof of Lemma 2.3 (Tuza.tex:90):
`τ(ℱ(H)) + 2q + u ≤ 3p + r`. -/
theorem lemma_colored_first_bound {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P Q : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    (hQ : IsFamilyPacking H (survivingTriangles H R P) Q) :
    familyTransversalNumber H (coloredTriangles H R) + 2 * #Q +
        privateRedCount (coloredTriangles H R) P R ≤
      3 * #P + privateRedCount (survivingTriangles H R P) Q R := by
  classical
  set ℬ := pairedBooks R P Q
  obtain ⟨hvalid, hle2, hdisj, hcard_ℬ, hcard_2, hmax⟩ := pairedBooks_props hP hQ
  have hle3 : ∀ B ∈ ℬ, #B.pages ≤ 3 := fun B hB => (hle2 B hB).trans (by omega)
  let Ppriv := privateRedTriangles (coloredTriangles H R) P R
  let U := redEdges Ppriv R
  let ℬpriv := ℬ.filter
    (fun B => #B.pages = 2 ∧ IsPrivateEdge (survivingTriangles H R P) B.spine)
  let Eopp := H.edgeFinset.filter (fun e => ∃ B ∈ ℬpriv, B.IsOppositeEdge H e)
  let C₁ := (bookCore ℬ \ U) ∪ Eopp
  have hU_sub_C : U ⊆ bookCore ℬ := by
    intro e heU
    obtain ⟨⟨s, hsPriv, hes⟩, heR⟩ := mem_redEdges_iff.mp heU
    have hsP : s ∈ P := (mem_privateRedTriangles_iff.mp hsPriv).1
    have heRP : e ∈ redEdges P R := mem_redEdges_iff.mpr ⟨⟨s, hsP, hes⟩, heR⟩
    let B : Book V := ⟨e, (P ∪ Q).filter (fun t => e ∈ triEdges t)⟩
    have hBℬ : B ∈ ℬ := Finset.mem_image.mpr ⟨e, heRP, rfl⟩
    exact spine_mem_bookCore hBℬ (hvalid B hBℬ)
  have hU_card : #U = privateRedCount (coloredTriangles H R) P R := by
    rw [privateRedCount_def]
    exact card_redEdges (IsFamilyPacking.mk
      ((privateRedTriangles_subset _ P R).trans hP.packing.subset)
      (hP.packing.isEdgeDisjoint.subset (privateRedTriangles_subset _ P R)))
  have hpriv_unpaired : ∀ s ∈ Ppriv, ∀ e ∈ triEdges s, e ∈ R →
      ((P ∪ Q).filter (fun t => e ∈ triEdges t)) = {s} := by
    intro s hsPriv e hes heR
    obtain ⟨hsP, e', he's, he'R, hpriv⟩ := mem_privateRedTriangles_iff.mp hsPriv
    obtain ⟨_, _, huniq_e⟩ := exists_unique_red_edge (hP.packing.subset hsP)
    have hee' : e = e' := (huniq_e e ⟨hes, heR⟩).trans (huniq_e e' ⟨he's, he'R⟩).symm
    subst hee'
    obtain ⟨t₀, _, huniq_t⟩ := isPrivateEdge_iff.mp hpriv
    have hst₀ : s = t₀ := huniq_t s ⟨hP.packing.subset hsP, hes⟩
    subst hst₀
    ext r
    simp only [Finset.mem_filter, Finset.mem_union, mem_singleton]
    constructor
    · rintro ⟨hrP | hrQ, her⟩
      · exact huniq_t r ⟨hP.packing.subset hrP, her⟩
      · exact huniq_t r ⟨survivingTriangles_subset R P (hQ.subset hrQ), her⟩
    · rintro rfl; exact ⟨Or.inl hsP, hes⟩
  have hC₁_trans : IsFamilyTransversal H (coloredTriangles H R) C₁ := by
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heCU | heO
      · exact mem_edgeSet_of_mem_bookCore hvalid (Finset.mem_sdiff.mp heCU).1
      · exact mem_edgeFinset.mp (Finset.mem_filter.mp heO).1
    · intro T hT
      by_cases hhit : ¬ Disjoint (triEdges T) (bookCore ℬ)
      · rw [Finset.not_disjoint_iff] at hhit
        obtain ⟨e, heT, heC⟩ := hhit
        by_cases heU : e ∈ U
        · obtain ⟨⟨s, hsPriv, hes⟩, heR⟩ := mem_redEdges_iff.mp heU
          obtain ⟨hsP, e', he's, he'R, hpriv⟩ := mem_privateRedTriangles_iff.mp hsPriv
          obtain ⟨_, _, huniq_e⟩ := exists_unique_red_edge (hP.packing.subset hsP)
          have hee' : e = e' := (huniq_e e ⟨hes, heR⟩).trans (huniq_e e' ⟨he's, he'R⟩).symm
          subst hee'
          obtain ⟨t₀, _, huniq_t⟩ := isPrivateEdge_iff.mp hpriv
          have hTs : T = s :=
            (huniq_t T ⟨hT, heT⟩).trans (huniq_t s ⟨hP.packing.subset hsP, hes⟩).symm
          subst hTs
          have h2b : #(triEdges T \ R) = 2 := card_blue_triEdges hT
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #(triEdges T \ R))
          obtain ⟨hbT, hbR⟩ := mem_sdiff.mp hb
          let B : Book V := ⟨e, (P ∪ Q).filter (fun r => e ∈ triEdges r)⟩
          have hBℬ : B ∈ ℬ :=
            Finset.mem_image.mpr ⟨e, mem_redEdges_iff.mpr ⟨⟨T, hsP, hes⟩, heR⟩, rfl⟩
          have hB1 : #B.pages = 1 := by
            change #((P ∪ Q).filter (fun r => e ∈ triEdges r)) = 1
            rw [hpriv_unpaired T hsPriv e hes heR, card_singleton]
          have hbC : b ∈ bookCore ℬ :=
            mem_bookCore_of_card_one hBℬ hB1
              (Book.mem_support_iff.mpr
                ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hsP, hes⟩, hbT⟩)
          have hb_notU : b ∉ U := fun hbU => hbR (mem_redEdges_iff.mp hbU).2
          exact ⟨b, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbC, hb_notU⟩), hbT⟩
        · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heC, heU⟩), heT⟩
      · push Not at hhit
        obtain ⟨B, hBℬ, u, v, x, y, h2, hsp, hpg, hT_eq⟩ :=
          lemma_books_avoiding hvalid hle3 (fun t ht => isNClique_of_mem_coloredTriangles ht)
            hmax hT hhit
        obtain ⟨e, heRP, hBeq⟩ := Finset.mem_image.mp hBℬ
        have hesp : B.spine = e := by rw [← hBeq]
        have heR : e ∈ R := (mem_redEdges_iff.mp heRP).2
        have huv_R : s(u, v) ∈ R := by rw [← hsp, hesp]; exact heR
        have hx_pg : ({u, v, x} : Finset V) ∈ B.pages := hpg ▸ by simp
        have hy_pg : ({u, v, y} : Finset V) ∈ B.pages := hpg ▸ by simp
        have hx_PQ : ({u, v, x} : Finset V) ∈ P ∪ Q := by
          rw [← hBeq] at hx_pg; exact (Finset.mem_filter.mp hx_pg).1
        have hy_PQ : ({u, v, y} : Finset V) ∈ P ∪ Q := by
          rw [← hBeq] at hy_pg; exact (Finset.mem_filter.mp hy_pg).1
        have hxy_ne : ({u, v, x} : Finset V) ≠ {u, v, y} := by
          intro heq
          have : #B.pages = 1 := by rw [hpg, heq]; simp
          omega
        have hT_cl := isNClique_of_mem_coloredTriangles hT
        have hxy_in_T : s(x, y) ∈ triEdges T := by
          rcases hT_eq with rfl | rfl <;>
            · obtain ⟨_, _, hxy⟩ := triple_ne_of_card_three hT_cl.card_eq
              exact mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxy⟩
        have hxy_edge : s(x, y) ∈ H.edgeSet := mem_edgeSet_of_mem_triEdges hT_cl hxy_in_T
        have hxy_adj : H.Adj x y := H.mem_edgeSet.mp hxy_edge
        have hx_F : ({u, v, x} : Finset V) ∈ coloredTriangles H R := by
          rcases Finset.mem_union.mp hx_PQ with h | h
          · exact hP.packing.subset h
          · exact survivingTriangles_subset R P (hQ.subset h)
        have hy_F : ({u, v, y} : Finset V) ∈ coloredTriangles H R := by
          rcases Finset.mem_union.mp hy_PQ with h | h
          · exact hP.packing.subset h
          · exact survivingTriangles_subset R P (hQ.subset h)
        obtain ⟨huv, hux, hvx⟩ :=
          triple_ne_of_card_three (mem_coloredTriangles_iff.mp hx_F).1.card_eq
        obtain ⟨_, huy, hvy⟩ :=
          triple_ne_of_card_three (mem_coloredTriangles_iff.mp hy_F).1.card_eq
        have hux_notR : s(u, x) ∉ R :=
          not_mem_red_of_other_edge hx_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩) huv_R
            (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux⟩) (by simp [hvx.symm, hux.symm])
        have huy_notR : s(u, y) ∉ R :=
          not_mem_red_of_other_edge hy_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩) huv_R
            (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huy⟩) (by simp [hvy.symm, huy.symm])
        have hvx_notR : s(v, x) ∉ R :=
          not_mem_red_of_other_edge hx_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩) huv_R
            (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvx⟩) (by simp [hux.symm, hvx.symm])
        have hvy_notR : s(v, y) ∉ R :=
          not_mem_red_of_other_edge hy_F (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩) huv_R
            (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvy⟩) (by simp [huy.symm, hvy.symm])
        have hxy_red : s(x, y) ∈ R := by
          obtain ⟨f, ⟨hfT, hfR⟩, _⟩ := exists_unique_red_edge hT
          rcases hT_eq with rfl | rfl
          · rw [triEdges_triple hux huy hxy_adj.ne] at hfT
            simp only [mem_insert, mem_singleton] at hfT
            rcases hfT with rfl | rfl | rfl
            · exact absurd hfR hux_notR
            · exact absurd hfR huy_notR
            · exact hfR
          · rw [triEdges_triple hvx hvy hxy_adj.ne] at hfT
            simp only [mem_insert, mem_singleton] at hfT
            rcases hfT with rfl | rfl | rfl
            · exact absurd hfR hvx_notR
            · exact absurd hfR hvy_notR
            · exact hfR
        have hxy_notRP : s(x, y) ∉ redEdges P R := by
          intro hmem
          let B' : Book V := ⟨s(x, y), (P ∪ Q).filter (fun r => s(x, y) ∈ triEdges r)⟩
          have hB'ℬ : B' ∈ ℬ := Finset.mem_image.mpr ⟨s(x, y), hmem, rfl⟩
          exact Finset.disjoint_left.mp hhit hxy_in_T (spine_mem_bookCore hB'ℬ (hvalid B' hB'ℬ))
        have huv_priv : IsPrivateEdge (survivingTriangles H R P) s(u, v) := by
          rcases Finset.mem_union.mp hx_PQ with hxP | hxQ <;>
            rcases Finset.mem_union.mp hy_PQ with hyP | hyQ
          · exact absurd (eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint hxP hyP
              (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
              (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)) hxy_ne
          · exact lemma_unique hP hxP huv_R (hQ.subset hyQ) hxy_adj hxy_red hxy_notRP
          · exact lemma_unique hP hyP huv_R (hQ.subset hxQ) hxy_adj.symm
              (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
          · exact absurd (eq_of_mem_triEdges_of_packing hQ.isEdgeDisjoint hxQ hyQ
              (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)
              (mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩)) hxy_ne
        have hBpriv : B ∈ ℬpriv := Finset.mem_filter.mpr ⟨hBℬ, h2, hsp ▸ huv_priv⟩
        have hopp : B.IsOppositeEdge H s(x, y) :=
          Book.isOppositeEdge_def.mpr ⟨h2, hxy_edge, u, v, x, y, hsp, rfl, hpg⟩
        have hmem_opp : s(x, y) ∈ Eopp :=
          Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy_edge, B, hBpriv, hopp⟩
        exact ⟨s(x, y), Finset.mem_union_right _ hmem_opp, hxy_in_T⟩
  have hcore_card : #(bookCore ℬ) + 2 * #Q = 3 * #P := by
    rw [card_bookCore hvalid hdisj]
    have h12 : ∀ B ∈ ℬ, (if #B.pages = 1 then 3 else 1) + (if #B.pages = 2 then 2 else 0) = 3 := by
      intro B hB
      have hpos : 1 ≤ #B.pages := Finset.card_pos.mpr (hvalid B hB).nonempty
      have hle := hle2 B hB
      split_ifs <;> omega
    have hsum : (∑ B ∈ ℬ, if #B.pages = 1 then 3 else 1) +
        (∑ B ∈ ℬ, if #B.pages = 2 then 2 else 0) = ∑ _B ∈ ℬ, 3 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h12
    have h2sum : (∑ B ∈ ℬ, if #B.pages = 2 then 2 else 0) = 2 * #Q := by
      have hite : (∑ B ∈ ℬ, if #B.pages = 2 then (2 : ℕ) else 0) =
          #(ℬ.filter (fun B => #B.pages = 2)) * 2 := by
        simp [Finset.sum_ite]
      rw [hite, hcard_2]
      omega
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    rw [hcard_ℬ, h2sum] at hsum
    exact hsum.trans (mul_comm _ _)
  have hℬpriv_le : #ℬpriv ≤ privateRedCount (survivingTriangles H R P) Q R := by
    have hsub : ℬpriv.image Book.spine ⊆
        redEdges (privateRedTriangles (survivingTriangles H R P) Q R) R := by
      intro e he
      obtain ⟨B, hBpriv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hBℬ, h2, hpriv⟩ := Finset.mem_filter.mp hBpriv
      obtain ⟨e', he'RP, rfl⟩ := Finset.mem_image.mp hBℬ
      have he'R : e' ∈ R := (mem_redEdges_iff.mp he'RP).2
      have hexQ : ∃ t ∈ Q, e' ∈ triEdges t := by
        by_contra hno
        push Not at hno
        have hsubP : (P ∪ Q).filter (fun r => e' ∈ triEdges r) ⊆
            P.filter (fun r => e' ∈ triEdges r) := by
          intro r hr
          obtain ⟨hrPQ, her⟩ := Finset.mem_filter.mp hr
          rcases Finset.mem_union.mp hrPQ with hrP | hrQ
          · exact Finset.mem_filter.mpr ⟨hrP, her⟩
          · exact absurd her (hno r hrQ)
        have hle1 : #(P.filter (fun r => e' ∈ triEdges r)) ≤ 1 :=
          Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ =>
            eq_of_mem_triEdges_of_packing hP.packing.isEdgeDisjoint (Finset.mem_filter.mp hs₁).1
              (Finset.mem_filter.mp hs₂).1 (Finset.mem_filter.mp hs₁).2
              (Finset.mem_filter.mp hs₂).2
        have hcard_le := (Finset.card_le_card hsubP).trans hle1
        change #((P ∪ Q).filter (fun r => e' ∈ triEdges r)) = 2 at h2
        omega
      obtain ⟨t, htQ, het⟩ := hexQ
      exact mem_redEdges_iff.mpr
        ⟨⟨t, mem_privateRedTriangles_iff.mpr ⟨htQ, e', het, he'R, hpriv⟩, het⟩, he'R⟩
    have hinj : Set.InjOn Book.spine (ℬpriv : Set (Book V)) := by
      intro B₁ hB₁ B₂ hB₂ heq
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)).1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)).1
      dsimp at heq; subst heq; rfl
    have hcard_r : #(redEdges (privateRedTriangles (survivingTriangles H R P) Q R) R) =
        privateRedCount (survivingTriangles H R P) Q R := by
      rw [privateRedCount_def]
      exact card_redEdges
        (IsFamilyPacking.mk
          ((privateRedTriangles_subset _ Q R).trans
            (hQ.subset.trans (survivingTriangles_subset R P)))
          (hQ.isEdgeDisjoint.subset (privateRedTriangles_subset _ Q R)))
    calc #ℬpriv = #(ℬpriv.image Book.spine) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(redEdges (privateRedTriangles (survivingTriangles H R P) Q R) R) :=
        Finset.card_le_card hsub
      _ = privateRedCount (survivingTriangles H R P) Q R := hcard_r
  have hEopp_le : #Eopp ≤ #ℬpriv :=
    card_opposite_edges_le (fun B hB => hvalid B (Finset.mem_filter.mp hB).1)
      (fun e he => (Finset.mem_filter.mp he).2)
  have hC₁_card : #C₁ + #U ≤ #(bookCore ℬ) + #Eopp := by
    have h1 : #C₁ ≤ #(bookCore ℬ \ U) + #Eopp := Finset.card_union_le _ _
    have h2 : #(bookCore ℬ \ U) + #U = #(bookCore ℬ) :=
      Finset.card_sdiff_add_card_eq_card hU_sub_C
    omega
  have htau := hC₁_trans.familyTransversalNumber_le
  omega

/-- Second transversal inequality in the proof of Lemma 2.3 (Tuza.tex:92):
`τ(ℱ(H)) + r ≤ 2p + 3q`. -/
theorem lemma_colored_second_bound {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P Q : Finset (Finset V)}
    (hP : IsFamilyPacking H (coloredTriangles H R) P)
    (hQ : IsMaximalFamilyPacking H (survivingTriangles H R P) Q) :
    familyTransversalNumber H (coloredTriangles H R) +
        privateRedCount (survivingTriangles H R P) Q R ≤
      2 * #P + 3 * #Q := by
  let Qpriv := privateRedTriangles (survivingTriangles H R P) Q R
  let D := redEdges Qpriv R
  let C₂ := (blueEdges P R ∪ packingEdges Q) \ D
  have hQ_sub_F : Q ⊆ coloredTriangles H R :=
    hQ.packing.subset.trans (survivingTriangles_subset R P)
  have hD_sub : D ⊆ blueEdges P R ∪ packingEdges Q := by
    intro e heD
    obtain ⟨⟨t, htPriv, het⟩, _⟩ := mem_redEdges_iff.mp heD
    have htQ : t ∈ Q := (mem_privateRedTriangles_iff.mp htPriv).1
    exact Finset.mem_union_right _ (mem_packingEdges_iff.mpr ⟨t, htQ, het⟩)
  have hD_card : #D = privateRedCount (survivingTriangles H R P) Q R := by
    rw [privateRedCount_def]
    exact card_redEdges
      (IsFamilyPacking.mk ((privateRedTriangles_subset _ Q R).trans hQ_sub_F)
        (hQ.packing.isEdgeDisjoint.subset (privateRedTriangles_subset _ Q R)))
  have hC₂_trans : IsFamilyTransversal H (coloredTriangles H R) C₂ := by
    apply IsFamilyTransversal.mk
    · intro e he
      have heU := (Finset.mem_sdiff.mp he).1
      rcases Finset.mem_union.mp heU with heB | heQ
      · exact mem_edgeSet_of_mem_packingEdges (fun s hs => hP.isEdgeDisjoint.isNClique hs)
          (blueEdges_subset_packingEdges P R heB)
      · exact mem_edgeSet_of_mem_packingEdges (fun t ht => hQ.packing.isEdgeDisjoint.isNClique ht)
          heQ
    · intro T hT
      by_cases hhitB : ¬ Disjoint (triEdges T) (blueEdges P R)
      · rw [Finset.not_disjoint_iff] at hhitB
        obtain ⟨e, heT, heB⟩ := hhitB
        have he_notD : e ∉ D := fun heD =>
          (mem_blueEdges_iff.mp heB).2 (mem_redEdges_iff.mp heD).2
        exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ heB, he_notD⟩, heT⟩
      · push Not at hhitB
        have hT_surv : T ∈ survivingTriangles H R P :=
          mem_survivingTriangles_iff.mpr ⟨hT, hhitB⟩
        obtain ⟨e, heT, heQ⟩ := hQ.exists_mem_packingEdges
          (fun t ht => isNClique_of_mem_coloredTriangles (survivingTriangles_subset R P ht)) hT_surv
        by_cases heD : e ∈ D
        · obtain ⟨⟨t, htPriv, het⟩, heR⟩ := mem_redEdges_iff.mp heD
          obtain ⟨htQ, e', he't, he'R, hpriv⟩ := mem_privateRedTriangles_iff.mp htPriv
          obtain ⟨_, _, huniq_e⟩ := exists_unique_red_edge (hQ_sub_F htQ)
          have hee' : e = e' := (huniq_e e ⟨het, heR⟩).trans (huniq_e e' ⟨he't, he'R⟩).symm
          subst hee'
          obtain ⟨t₀, _, huniq_t⟩ := isPrivateEdge_iff.mp hpriv
          have hTt : T = t :=
            (huniq_t T ⟨hT_surv, heT⟩).trans (huniq_t t ⟨hQ.packing.subset htQ, het⟩).symm
          subst hTt
          have h2b : #(triEdges T \ R) = 2 := card_blue_triEdges hT
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < #(triEdges T \ R))
          obtain ⟨hbT, hbR⟩ := mem_sdiff.mp hb
          have hb_notD : b ∉ D := fun hbD => hbR (mem_redEdges_iff.mp hbD).2
          exact ⟨b, Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (mem_packingEdges_iff.mpr ⟨T, htQ, hbT⟩), hb_notD⟩, hbT⟩
        · exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ heQ, heD⟩, heT⟩
  have htau := hC₂_trans.familyTransversalNumber_le
  have hcard_sdiff : #C₂ + #D = #(blueEdges P R ∪ packingEdges Q) :=
    Finset.card_sdiff_add_card_eq_card hD_sub
  have hcard_u : #(blueEdges P R ∪ packingEdges Q) ≤ #(blueEdges P R) + #(packingEdges Q) :=
    Finset.card_union_le _ _
  have hBP := card_blueEdges hP
  have hEQ := card_packingEdges hQ.packing.isEdgeDisjoint
  omega

/-- **Lemma 2.3, Part 1** (`\label{eq:colored-bound}` in `ℕ`):
`3 * τ(ℱ(H)) + 2 * u ≤ 8 * p`. -/
theorem lemma_colored_bound_nat {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P) :
    3 * familyTransversalNumber H (coloredTriangles H R) +
        2 * privateRedCount (coloredTriangles H R) P R ≤
      8 * #P := by
  obtain ⟨Q, hQ⟩ := exists_isMaxFamilyPacking H (survivingTriangles H R P)
  have h1 := lemma_colored_first_bound hP hQ.packing
  have h2 := lemma_colored_second_bound hP.packing hQ.isMaximal
  have hr : privateRedCount (survivingTriangles H R P) Q R ≤ #Q :=
    privateRedCount_le_card _ _ _
  omega

/-- **Lemma 2.3, Part 2** (`\label{eq:colored-refined}` in `ℕ`):
`4 * τ(ℱ(H)) + u ≤ 9 * p + 6 * q`. -/
theorem lemma_colored_refined_nat {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P Q : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    (hQ : IsMaxFamilyPacking H (survivingTriangles H R P) Q) :
    4 * familyTransversalNumber H (coloredTriangles H R) +
        privateRedCount (coloredTriangles H R) P R ≤
      9 * #P + 6 * #Q := by
  classical
  have h1 := lemma_colored_first_bound hP hQ.packing
  let H' := H.deleteEdges (blueEdges P R : Set (Sym2 V))
  have hF_eq : coloredTriangles H' R = survivingTriangles H R P :=
    (survivingTriangles_def H R P).symm
  have hQ_H' : IsMaxFamilyPacking H' (coloredTriangles H' R) Q := by
    have hpack_iff : ∀ Q', IsFamilyPacking H' (coloredTriangles H' R) Q' ↔
        IsFamilyPacking H (survivingTriangles H R P) Q' := by
      intro Q'
      rw [isFamilyPacking_def, isFamilyPacking_def, hF_eq]
      refine and_congr_right fun hsub => ?_
      rw [isEdgeDisjointTriangleFamily_def, isEdgeDisjointTriangleFamily_def]
      refine and_congr_left fun _ => ⟨fun h t ht => (h t ht).mono (H.deleteEdges_le _),
        fun _ t ht => isNClique_deleteEdges_iff.mpr
          ⟨(mem_coloredTriangles_iff.mp (survivingTriangles_subset R P (hsub ht))).1,
           (mem_survivingTriangles_iff.mp (hsub ht)).2⟩⟩
    exact isMaxFamilyPacking_def.mpr
      ⟨(hpack_iff Q).mpr hQ.packing, fun Q' hQ' => hQ.card_le ((hpack_iff Q').mp hQ')⟩
  have hbound_H' := lemma_colored_bound_nat hQ_H'
  obtain ⟨X, hX_trans, hX_card⟩ := exists_isFamilyTransversal_card_eq
    (G := H') (𝒯 := coloredTriangles H' R) (fun t ht => isNClique_of_mem_coloredTriangles ht)
  have hBX_trans : IsFamilyTransversal H (coloredTriangles H R) (blueEdges P R ∪ X) := by
    apply IsFamilyTransversal.mk
    · intro e he
      rcases Finset.mem_union.mp he with heB | heX
      · exact mem_edgeSet_of_mem_packingEdges (fun s hs => hP.packing.isEdgeDisjoint.isNClique hs)
          (blueEdges_subset_packingEdges P R heB)
      · exact SimpleGraph.edgeSet_mono (H.deleteEdges_le _) (hX_trans.edge_mem heX)
    · intro T hT
      by_cases hhitB : ¬ Disjoint (triEdges T) (blueEdges P R)
      · rw [Finset.not_disjoint_iff] at hhitB
        obtain ⟨e, heT, heB⟩ := hhitB
        exact ⟨e, Finset.mem_union_left _ heB, heT⟩
      · push Not at hhitB
        obtain ⟨e, heX, heT⟩ :=
          hX_trans.hits (hF_eq ▸ mem_survivingTriangles_iff.mpr ⟨hT, hhitB⟩)
        exact ⟨e, Finset.mem_union_right _ heX, heT⟩
  have htau_le : familyTransversalNumber H (coloredTriangles H R) ≤
      2 * #P + familyTransversalNumber H' (coloredTriangles H' R) := by
    calc
      familyTransversalNumber H (coloredTriangles H R)
          ≤ #(blueEdges P R ∪ X) := hBX_trans.familyTransversalNumber_le
      _ ≤ #(blueEdges P R) + #X := Finset.card_union_le _ _
      _ = 2 * #P + familyTransversalNumber H' (coloredTriangles H' R) := by
        rw [card_blueEdges hP.packing, hX_card]
  rw [hF_eq] at hbound_H' htau_le
  omega

/-- **Lemma 2.3**: Let `P` be a maximum packing in `ℱ(H)` and `Q` a
maximum packing in `ℱ_P`, with `p = #P`, `q = #Q`, and `u` the number of members of `P` whose
red edge is private in `ℱ(H)`. Then
* `τ(ℱ(H)) ≤ (8 / 3) p - (2 / 3) u`, and
* `τ(ℱ(H)) ≤ (9 / 4) p + (3 / 2) q - (1 / 4) u`. -/
theorem lemma_colored {H : SimpleGraph V} [Fintype V] [DecidableRel H.Adj]
    {R : Finset (Sym2 V)} {P Q : Finset (Finset V)}
    (hP : IsMaxFamilyPacking H (coloredTriangles H R) P)
    (hQ : IsMaxFamilyPacking H (survivingTriangles H R P) Q) :
    (familyTransversalNumber H (coloredTriangles H R) : ℚ) ≤
        (8 / 3 : ℚ) * (#P : ℚ) -
          (2 / 3 : ℚ) * (privateRedCount (coloredTriangles H R) P R : ℚ) ∧
      (familyTransversalNumber H (coloredTriangles H R) : ℚ) ≤
        (9 / 4 : ℚ) * (#P : ℚ) + (3 / 2 : ℚ) * (#Q : ℚ) -
          (1 / 4 : ℚ) * (privateRedCount (coloredTriangles H R) P R : ℚ) := by
  have h1 : (3 * familyTransversalNumber H (coloredTriangles H R) +
      2 * privateRedCount (coloredTriangles H R) P R : ℚ) ≤ (8 * #P : ℚ) := by
    exact_mod_cast lemma_colored_bound_nat hP
  have h2 : (4 * familyTransversalNumber H (coloredTriangles H R) +
      privateRedCount (coloredTriangles H R) P R : ℚ) ≤ (9 * #P + 6 * #Q : ℚ) := by
    exact_mod_cast lemma_colored_refined_nat hP hQ
  constructor <;> linarith

end Papers.arxiv_2609_13831
