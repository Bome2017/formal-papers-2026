module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25188.TimeDilationScheme

/-!
# Time-Dilation Closed-Family Preservation and Local Rule

This module proves closure of `tdClosedFamily` under `flipOrDilateTDVertex` and constructs the
time-dilation local rule `tdLocalRule` for Section 4.3, Example 4.3, and Figures
`Dynamic_ex2_{1..4}` of Pablo Arrighi, Marin Costes, and
Luidnel Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`), under standard Lean axioms.

## Main declarations and source correspondence

* `main.tex` (Section 4.3, lines 1914–1974;
  `figs/Dynamic_ex2_{1..4}.tex`):
  - Closed-family invariance: `flipOrDilateTDVertex_mem_tdClosedFamily`.
  - Time-dilation local rule: `tdLocalRule`, `tdLocalRule_apply_of_mem_dom`,
    `tdLocalRule_preservesInternalPositions`, `tdLocalRule_apply_disk_parts`,
    `tdLocalRule_apply_red`, `tdLocalRule_apply_green`, `tdLocalRule_apply_normal`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

private lemma causalGraph_ext_of_internal_edges {X Pi Sigma : Type*}
    {G H : CausalGraph X Pi Sigma} (hI : G.internal = H.internal) (hE : G.edges = H.edges)
    (hS : ∀ z ∈ G.internal, G.state z = H.state z) : G = H :=
  CausalGraph.ext hI (Set.ext fun z ↦ by rw [G.mem_border_iff, H.mem_border_iff, hI, hE]) hE hS

private lemma mem_actGraph_edges_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨u, p⟩, ⟨v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨R.toNameEquiv.symm u, p⟩, ⟨R.toNameEquiv.symm v, q⟩) ∈ G.edges := by
  rw [R.actGraph_edges]
  refine ⟨fun ⟨⟨⟨a, pa⟩, ⟨b, pb⟩⟩, he, hEq⟩ ↦ ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at hEq
  rcases hEq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; simpa using he

private lemma actGraph_edge_map_iff {X Pi Sigma : Type*} (R : Renaming X)
    (G : CausalGraph X Pi Sigma) {u v : Name X} {p q : Pi} :
    (⟨R.toNameEquiv u, p⟩, ⟨R.toNameEquiv v, q⟩) ∈ (R.actGraph G).edges ↔
      (⟨u, p⟩, ⟨v, q⟩) ∈ G.edges := by
  rw [mem_actGraph_edges_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-! ### 1. Closure of `tdClosedFamily` under `flipOrDilateTDVertex` -/

private lemma isTDStandardLineGraph_flip_timeZero {L : CausalGraph ℤ TDPort TDState}
    (hL : L ∈ tdClosedFamily) {dir lp : ℤ → Bool} {σ : ℤ → TDState}
    (hI : ∀ u : Name ℤ, u ∈ L.internal ↔ u.time = 0) (hB : L.border = ∅)
    (hS : ∀ x : ℤ, L.state ⟨0, x⟩ = some (σ x))
    (hE : L.edges = {e | ∃ k : ℤ,
      let q : TDPort := if lp k then .l else .l'
      if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, q⟩)
      else e = (⟨⟨0, k + 1⟩, q⟩, ⟨⟨0, k⟩, .r⟩)})
    {a b c : Name ℤ} (ha : a ∈ L.internal) (hb : b ∈ L.internal) (hc : c ∈ L.internal)
    {pa pc : TDPort} (hpa : pa.isLeft = true) (hpc : pc.isLeft = true)
    (h_l : (⟨a, pa⟩, ⟨b, .r⟩) ∈ L.edges) (h_r : (⟨a, .r⟩, ⟨c, pc⟩) ∈ L.edges)
    (dilate : Bool) (sa' sb' sc' : TDState) :
    IsTDStandardLineGraph
      (flipOrDilateTDVertex hL ha hb hc hpa hpc h_l h_r dilate sa' sb' sc') := by
  let k : ℤ := a.pos
  have ha₀ : a = ⟨0, k⟩ := Name.ext ((hI a).mp ha) rfl
  have hb₀ : b = ⟨0, k - 1⟩ ∧ dir (k - 1) = false ∧
      (if lp (k - 1) then .l else .l') = pa := by
    obtain ⟨m, hm⟩ := hE ▸ (ha₀ ▸ h_l)
    by_cases hd : dir m <;> simp only [hd, ↓reduceIte] at hm
    · exfalso; have hp := congrArg (·.1.port) hm; cases pa <;> simp at hpa hp
    · have hmk : m = k - 1 := by
        have hp := congrArg (·.1.vertex.pos) hm.symm; dsimp at hp; omega
      subst hmk; exact ⟨congrArg (·.2.vertex) hm, Bool.eq_false_iff.mpr hd,
        (congrArg (·.1.port) hm).symm⟩
  have hc₀ : c = ⟨0, k + 1⟩ ∧ dir k = true ∧ (if lp k then .l else .l') = pc := by
    obtain ⟨m, hm⟩ := hE ▸ (ha₀ ▸ h_r)
    by_cases hd : dir m <;> simp only [hd, ↓reduceIte] at hm
    · have hmk : m = k := congrArg (·.1.vertex.pos) hm.symm
      subst hmk; exact ⟨congrArg (·.2.vertex) hm, hd, (congrArg (·.2.port) hm).symm⟩
    · exfalso; have hp := congrArg (·.1.port) hm
      by_cases hlp : lp m <;> simp [hlp] at hp
  let R_s : Renaming ℤ := ⟨Equiv.refl ℤ, fun x ↦ if x = k then -1 else 0⟩
  let dir' : ℤ → Bool := fun m ↦ if m = k - 1 then true else if m = k then dilate else dir m
  let lp' : ℤ → Bool := fun m ↦ if m = k - 1 then true else if m = k then !dilate else lp m
  let σ' : ℤ → TDState := fun m ↦
    if m = k then sa' else if m = k - 1 then sb' else if m = k + 1 then sc' else σ m
  have hR_act (t x : ℤ) : R_s.toNameEquiv ⟨t, x⟩ = ⟨t + (if x = k then -1 else 0), x⟩ := by
    ext <;> simp [R_s]
  have hR_symm (t x : ℤ) :
      R_s.toNameEquiv.symm ⟨t, x⟩ = ⟨t + (if x = k then 1 else 0), x⟩ := by
    rw [Equiv.symm_apply_eq]; ext <;> simp [R_s]; split_ifs <;> omega
  rw [isTDStandardLineGraph_def]
  refine ⟨R_s, dir', lp', σ', fun ⟨t, x⟩ ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · rw [R_s.actGraph_internal, Set.mem_image_equiv, flipOrDilateTDVertex_internal, ha₀, hR_symm]
    by_cases hxk : x = k <;> simp [hxk, hI]
  · rw [R_s.actGraph_border, flipOrDilateTDVertex_border, hB, Set.image_empty]
  · rw [R_s.actGraph_state, flipOrDilateTDVertex_state, hR_symm]; dsimp only [σ']
    by_cases hxk : x = k; · subst hxk; simp [ha₀]
    have h01 : (⟨0, x⟩ : Name ℤ) ≠ ⟨0 + 1, k⟩ := fun h ↦ by cases h
    have h0k : (⟨0, x⟩ : Name ℤ) ≠ ⟨0, k⟩ := fun h ↦ hxk (congrArg Name.pos h)
    simp only [hxk, ↓reduceIte, add_zero, ha₀, hb₀.1, hc₀.1, h01, h0k, hS x]
    by_cases hxb : x = k - 1
    · simp [hxb]
    · by_cases hxc : x = k + 1
      · simp [hxc, show k + 1 ≠ k - 1 by omega]
      · simp [hxb, hxc]
  · rw [R_s.actGraph_edges, flipOrDilateTDVertex_edges]; ext e
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, rfl | h2 | ⟨he₀, hne₀⟩, rfl⟩
      · refine ⟨k - 1, ?_⟩; dsimp only [dir', lp']
        simp [hb₀.1, ha₀, hR_act, show k - 1 ≠ k by omega]
      · refine ⟨k, ?_⟩; dsimp only [dir', lp']
        by_cases hd : dilate <;> simp only [hd, ↓reduceIte] at h2 ⊢ <;> subst h2 <;>
          simp [ha₀, hc₀.1, hR_act, show k ≠ k - 1 by omega, show k + 1 ≠ k by omega]
      · rcases hE ▸ he₀ with ⟨m, hm⟩
        have hm1 : m ≠ k - 1 := fun h ↦ hne₀ (Or.inl (by
          subst h; simpa [hb₀.2.1, ha₀, hb₀.1, hb₀.2.2, show k - 1 + 1 = k by omega] using hm))
        have hm2 : m ≠ k := fun h ↦
          hne₀ (Or.inr (by subst h; simpa [hc₀.2.1, ha₀, hc₀.1, hc₀.2.2] using hm))
        have hm3 : m + 1 ≠ k := by omega
        refine ⟨m, ?_⟩; dsimp only [dir', lp']; simp only [hm1, hm2, ↓reduceIte]
        by_cases hd : dir m <;> simp only [hd, ↓reduceIte] at hm ⊢ <;> subst hm <;>
          simp [hR_act, hm2, hm3]
    · rintro ⟨m, hm⟩
      by_cases hm1 : m = k - 1
      · cases hm1; dsimp only [dir', lp'] at hm; simp only [↓reduceIte] at hm; subst hm
        exact ⟨_, Or.inl rfl,
          by simp [hb₀.1, ha₀, hR_act, show k - 1 ≠ k by omega, show k - 1 + 1 = k by omega]⟩
      by_cases hm2 : m = k
      · cases hm2; dsimp only [dir', lp'] at hm; simp only [hm1, ↓reduceIte] at hm
        refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
        by_cases hd : dilate
        · simp only [hd, ↓reduceIte, Bool.not_true] at hm ⊢; subst hm
          simp [hc₀.1, ha₀, hR_act, show k + 1 ≠ k by omega]
        · simp only [hd, ↓reduceIte, Bool.not_false] at hm ⊢; subst hm
          simp [hc₀.1, ha₀, hR_act, show k + 1 ≠ k by omega]
      dsimp only [dir', lp'] at hm; simp only [hm1, hm2, ↓reduceIte] at hm
      have hm3 : m + 1 ≠ k := by omega
      refine ⟨e, Or.inr (Or.inr ⟨hE ▸ ⟨m, hm⟩, ?_⟩), ?_⟩
      · by_cases hd : dir m <;> simp only [hd, ↓reduceIte] at hm <;> subst hm <;>
          rintro (h | h) <;> rw [ha₀] at h <;>
          (have hp := congrArg (·.1.vertex.pos) h; dsimp at hp; omega)
      · by_cases hd : dir m <;> simp only [hd, ↓reduceIte] at hm <;> subst hm <;>
          simp [hR_act, hm2, hm3]

private lemma flipOrDilateTDVertex_eq_induce_of_le {G H : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) (hH : H ∈ tdClosedFamily) (hle : H ≤ G)
    {u v w : Name ℤ} (hu : u ∈ H.internal) (hv : v ∈ H.internal) (hw : w ∈ H.internal)
    {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ H.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ H.edges)
    (dil : Bool) (su' sv' sw' : TDState) :
    flipOrDilateTDVertex hH hu hv hw hpl hpw hel her dil su' sv' sw' =
      (flipOrDilateTDVertex hG (CausalGraph.internal_subset_of_le hle hu)
        (CausalGraph.internal_subset_of_le hle hv) (CausalGraph.internal_subset_of_le hle hw)
        hpl hpw (CausalGraph.edges_subset_of_le hle hel)
        (CausalGraph.edges_subset_of_le hle her) dil su' sv' sw').induce
          (insert ⟨u.time + 1, u.pos⟩ (H.internal \ {u})) := by
  have haG := CausalGraph.internal_subset_of_le hle hu
  let G₀' := flipOrDilateTDVertex hG haG (CausalGraph.internal_subset_of_le hle hv)
    (CausalGraph.internal_subset_of_le hle hw) hpl hpw (CausalGraph.edges_subset_of_le hle hel)
    (CausalGraph.edges_subset_of_le hle her) dil su' sv' sw'
  let U' : Set (Name ℤ) := insert ⟨u.time + 1, u.pos⟩ (H.internal \ {u})
  have hU'_sub : U' ⊆ G₀'.internal :=
    flipOrDilateTDVertex_internal .. ▸ Set.insert_subset_insert
      (Set.sdiff_subset_sdiff_left (CausalGraph.internal_subset_of_le hle))
  have ha'notV : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∉ G.verts :=
    (tdFlip_basics hG haG (CausalGraph.internal_subset_of_le hle hv)
      (CausalGraph.internal_subset_of_le hle hw) hpl hpw
      (CausalGraph.edges_subset_of_le hle hel) (CausalGraph.edges_subset_of_le hle her)).2.1
  refine causalGraph_ext_of_internal_edges
    (by rw [flipOrDilateTDVertex_internal, G₀'.induce_internal, Set.inter_eq_right.mpr hU'_sub])
    ?_ fun z hz ↦ ?_
  · rw [flipOrDilateTDVertex_edges, G₀'.induce_edges, Set.inter_eq_right.mpr hU'_sub]
    have hH_eq := CausalGraph.le_iff_eq_induce_internal.mp hle
    ext e; simp only [G₀', flipOrDilateTDVertex_edges, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (rfl | h2 | ⟨heH, hne⟩)
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · refine ⟨Or.inr (Or.inl h2), ?_⟩
        by_cases hd : dil <;> simp only [hd, ↓reduceIte] at h2 <;> subst h2 <;>
          [exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl)]
      · have hn1 : e.1.vertex ≠ u := fun h ↦
          hne (edge_eq_of_touch_tdSource hH hpl hel her heH (Or.inl h))
        have hn2 : e.2.vertex ≠ u := fun h ↦
          hne (edge_eq_of_touch_tdSource hH hpl hel her heH (Or.inr h))
        rw [hH_eq, CausalGraph.induce_edges,
          Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hle)] at heH
        exact ⟨Or.inr (Or.inr ⟨heH.1, hne⟩),
          heH.2.imp (fun h ↦ Or.inr ⟨h, hn1⟩) (fun h ↦ Or.inr ⟨h, hn2⟩)⟩
    · rintro ⟨rfl | h2 | ⟨heG, hne⟩, htouch⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ⟨?_, hne⟩)
        rw [hH_eq, CausalGraph.induce_edges,
          Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hle)]
        refine ⟨heG, ?_⟩
        rcases htouch with (h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩)
        exacts [absurd (h1 ▸ (G.edges_mem_verts heG).1) ha'notV, Or.inl h1,
          absurd (h2 ▸ (G.edges_mem_verts heG).2) ha'notV, Or.inr h2]
  · rw [flipOrDilateTDVertex_internal] at hz
    rw [G₀'.induce_state_of_mem U' ⟨hU'_sub hz, hz⟩, flipOrDilateTDVertex_state,
      flipOrDilateTDVertex_state]
    rcases hz with rfl | ⟨hzH, _⟩
    · simp
    · simp [CausalGraph.state_eq_of_le hle hzH]

private lemma flipOrDilateTDVertex_join_left {A B : CausalGraph ℤ TDPort TDState}
    (hAB_d : Disjoint A.verts B.verts) (hAB_c : CausalGraph.Compatible A B)
    (hAm : A ∈ tdClosedFamily) (hBm : B ∈ tdClosedFamily) (hJm : A.join B ∈ tdClosedFamily)
    {a b c : Name ℤ} (haA : a ∈ A.internal) (haI : a ∈ (A.join B).internal)
    (hbI : b ∈ (A.join B).internal) (hcI : c ∈ (A.join B).internal)
    {pa pc : TDPort} (hpa : pa.isLeft = true) (hpc : pc.isLeft = true)
    (hlJ : (⟨a, pa⟩, ⟨b, .r⟩) ∈ (A.join B).edges)
    (hrJ : (⟨a, .r⟩, ⟨c, pc⟩) ∈ (A.join B).edges)
    (dil : Bool) (sa' sb' sc' : TDState)
    (hFA : ∀ (hb : b ∈ A.internal) (hc : c ∈ A.internal)
      (hl : (⟨a, pa⟩, ⟨b, .r⟩) ∈ A.edges) (hr : (⟨a, .r⟩, ⟨c, pc⟩) ∈ A.edges),
      flipOrDilateTDVertex hAm haA hb hc hpa hpc hl hr dil sa' sb' sc' ∈ tdClosedFamily) :
    flipOrDilateTDVertex hJm haI hbI hcI hpa hpc hlJ hrJ dil sa' sb' sc' ∈ tdClosedFamily := by
  have haNotB : a ∉ B.verts := Set.disjoint_left.mp hAB_d (A.mem_verts_iff.mpr (Or.inl haA))
  have hlA : (⟨a, pa⟩, ⟨b, .r⟩) ∈ A.edges :=
    (CausalGraph.join_edges hAB_c ▸ hlJ).resolve_right
      fun hB ↦ haNotB (B.edges_mem_verts hB).1
  have hrA : (⟨a, .r⟩, ⟨c, pc⟩) ∈ A.edges :=
    (CausalGraph.join_edges hAB_c ▸ hrJ).resolve_right
      fun hB ↦ haNotB (B.edges_mem_verts hB).1
  have hbA : b ∈ A.internal :=
    (CausalGraph.join_internal hAB_c ▸ hbI).resolve_right fun hBI ↦
      Set.disjoint_left.mp hAB_d (A.edges_mem_verts hlA).2 (B.mem_verts_iff.mpr (Or.inl hBI))
  have hcA : c ∈ A.internal :=
    (CausalGraph.join_internal hAB_c ▸ hcI).resolve_right fun hBI ↦
      Set.disjoint_left.mp hAB_d (A.edges_mem_verts hrA).2 (B.mem_verts_iff.mpr (Or.inl hBI))
  let A' := flipOrDilateTDVertex hAm haA hbA hcA hpa hpc hlA hrA dil sa' sb' sc'
  have hpos : Disjoint (Name.posSet A'.verts) (Name.posSet B.verts) := by
    rw [flipOrDilateTDVertex_posSet_verts]
    exact (CausalGraph.compatible_iff_disjoint_posSet_of_disjoint_verts hAB_d).mp hAB_c
  have hA'B_c : CausalGraph.Compatible A' B :=
    CausalGraph.compatible_of_disjoint_posSet_verts hpos
  suffices hEq : flipOrDilateTDVertex hJm haI hbI hcI hpa hpc hlJ hrJ dil sa' sb' sc' =
      A'.join B from
    hEq ▸ isClosedFamily_tdClosedFamily.disjoint_posSet_join_mem (hFA hbA hcA hlA hrA) hBm hpos
  refine causalGraph_ext_of_internal_edges ?_ ?_ fun z hz ↦ ?_
  · rw [flipOrDilateTDVertex_internal, CausalGraph.join_internal hA'B_c,
      flipOrDilateTDVertex_internal, CausalGraph.join_internal hAB_c]
    have haN : a ∉ B.internal := fun h ↦ haNotB (B.mem_verts_iff.mpr (Or.inl h))
    ext x; by_cases hxa : x = a
    · simp [hxa, haN]
    · simp [hxa]; tauto
  · rw [flipOrDilateTDVertex_edges, CausalGraph.join_edges hA'B_c, flipOrDilateTDVertex_edges,
      CausalGraph.join_edges hAB_c]
    have hnotB : ∀ {e}, e ∈ B.edges → ¬ (e = (⟨a, pa⟩, ⟨b, .r⟩) ∨ e = (⟨a, .r⟩, ⟨c, pc⟩)) :=
      fun heB h ↦ haNotB (h.elim (fun r ↦ (B.edges_mem_verts (r ▸ heB)).1)
        (fun r ↦ (B.edges_mem_verts (r ▸ heB)).1))
    ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rcases h with rfl | h2 | ⟨hA | hB, _⟩ <;> tauto,
      fun h ↦ by rcases h with (rfl | h2 | ⟨hA, _⟩) | hB <;> try tauto
                 exact Or.inr (Or.inr ⟨Or.inr hB, hnotB hB⟩)⟩
  · rw [flipOrDilateTDVertex_internal, CausalGraph.join_internal hAB_c] at hz
    rcases hz with rfl | ⟨hzA | hzB, hza⟩
    · rw [CausalGraph.join_state_left hA'B_c (flipOrDilateTDVertex_internal .. ▸ Or.inl rfl),
        flipOrDilateTDVertex_state, flipOrDilateTDVertex_state]; simp
    · rw [CausalGraph.join_state_left hA'B_c
          (flipOrDilateTDVertex_internal .. ▸ Or.inr ⟨hzA, hza⟩),
        flipOrDilateTDVertex_state, flipOrDilateTDVertex_state]
      simp [CausalGraph.join_state_left hAB_c hzA]
    · have hzV := B.mem_verts_iff.mpr (Or.inl hzB)
      have hzNA' := Set.disjoint_left.mp
        (CausalGraph.disjoint_verts_of_disjoint_posSet hpos).symm hzV
      have hzNA := Set.disjoint_left.mp hAB_d.symm hzV
      have hza' : z ≠ ⟨a.time + 1, a.pos⟩ := fun h ↦
        hzNA' (h ▸ flipOrDilateTDVertex_verts .. ▸ Set.mem_insert _ _)
      have hzb : z ≠ b := fun h ↦ hzNA (h ▸ A.mem_verts_iff.mpr (Or.inl hbA))
      have hzc : z ≠ c := fun h ↦ hzNA (h ▸ A.mem_verts_iff.mpr (Or.inl hcA))
      have hza : z ≠ a := fun h ↦ hzNA (h ▸ A.mem_verts_iff.mpr (Or.inl haA))
      rw [CausalGraph.join_state_right hA'B_c hzB, flipOrDilateTDVertex_state,
        CausalGraph.join_state_right hAB_c hzB]
      simp [hza', hzb, hzc, hza]

/-- `tdClosedFamily` is closed under local past-vertex rewriting and dilation
`flipOrDilateTDVertex`. -/
theorem flipOrDilateTDVertex_mem_tdClosedFamily {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} (hu : u ∈ G.internal) (hv : v ∈ G.internal)
    (hw : w ∈ G.internal) {pl pw : TDPort} (hpl : pl.isLeft = true) (hpw : pw.isLeft = true)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    flipOrDilateTDVertex hG hu hv hw hpl hpw hel her dilate su' sv' sw' ∈ tdClosedFamily := by
  let P : CausalGraph ℤ TDPort TDState → Prop := fun H ↦ ∃ hH : H ∈ tdClosedFamily,
    ∀ {a b c : Name ℤ} (ha : a ∈ H.internal) (hb : b ∈ H.internal) (hc : c ∈ H.internal)
      {pa pc : TDPort} (hpa : pa.isLeft = true) (hpc : pc.isLeft = true)
      (hl : (⟨a, pa⟩, ⟨b, .r⟩) ∈ H.edges) (hr : (⟨a, .r⟩, ⟨c, pc⟩) ∈ H.edges)
      (dil : Bool) (sa' sb' sc' : TDState),
      flipOrDilateTDVertex hH ha hb hc hpa hpc hl hr dil sa' sb' sc' ∈ tdClosedFamily
  rw [tdClosedFamily_def] at hG
  refine (closedClosure_minimal (S := {H | P H})
    ⟨fun {H} ⟨hH, hF⟩ R ↦ ⟨isClosedFamily_tdClosedFamily.renaming_mem hH R,
      fun {a b c} ha hb hc {pa pc} hpa hpc hl hr dil sa' sb' sc' ↦ ?_⟩,
     fun {G₀ H₀} ⟨hG₀, hF₀⟩ hle ↦ ⟨isClosedFamily_tdClosedFamily.le_mem hG₀ hle,
      fun {a b c} ha hb hc {pa pc} hpa hpc hl hr dil sa' sb' sc' ↦ ?_⟩,
     fun {G₁ G₂} ⟨h₁, hF₁⟩ ⟨h₂, hF₂⟩ hdisj hcomp ↦
      ⟨isClosedFamily_tdClosedFamily.disjoint_join_mem h₁ h₂ hdisj hcomp,
       fun {a b c} ha hb hc {pa pc} hpa hpc hl hr dil sa' sb' sc' ↦ ?_⟩⟩
    (fun G₀ hG₀ ↦ ⟨tdInfiniteLineGraphs_subset_tdClosedFamily hG₀,
      fun {a b c} ha hb hc {pa pc} hpa hpc hl hr dil sa' sb' sc' ↦ ?_⟩) hG).2
    hu hv hw hpl hpw hel her dilate su' sv' sw'
  · obtain ⟨a₀, ha₀, rfl⟩ := (R.actGraph_internal H ▸ ha : _ ∈ _ '' _)
    obtain ⟨b₀, hb₀, rfl⟩ := (R.actGraph_internal H ▸ hb : _ ∈ _ '' _)
    obtain ⟨c₀, hc₀, rfl⟩ := (R.actGraph_internal H ▸ hc : _ ∈ _ '' _)
    have hmem := isClosedFamily_tdClosedFamily.renaming_mem (hF ha₀ hb₀ hc₀ hpa hpc
      ((actGraph_edge_map_iff R H).mp hl) ((actGraph_edge_map_iff R H).mp hr) dil sa' sb' sc') R
    rwa [actGraph_flipOrDilateTDVertex] at hmem
  · have hH₀ := isClosedFamily_tdClosedFamily.le_mem hG₀ hle
    rw [flipOrDilateTDVertex_eq_induce_of_le hG₀ hH₀ hle ha hb hc hpa hpc hl hr]
    exact isClosedFamily_tdClosedFamily.le_mem (hF₀ ..) (CausalGraph.induce_le _ _)
  · have hJ := isClosedFamily_tdClosedFamily.disjoint_join_mem h₁ h₂ hdisj hcomp
    rcases (CausalGraph.join_internal hcomp ▸ ha) with ha₁ | ha₂
    · exact flipOrDilateTDVertex_join_left hdisj hcomp h₁ h₂ hJ ha₁ ha hb hc hpa hpc hl hr
        dil sa' sb' sc' fun hb' hc' hl' hr' ↦
          hF₁ ha₁ hb' hc' hpa hpc hl' hr' dil sa' sb' sc'
    · have hcomm := CausalGraph.join_comm G₁ G₂
      exact (flipOrDilateTDVertex_eq_of_eq hcomm rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm ▸
        flipOrDilateTDVertex_join_left hdisj.symm hcomp.symm h₂ h₁ (hcomm ▸ hJ) ha₂ (hcomm ▸ ha)
          (hcomm ▸ hb) (hcomm ▸ hc) hpa hpc (hcomm ▸ hl) (hcomm ▸ hr) dil sa' sb' sc'
          fun hb' hc' hl' hr' ↦ hF₂ ha₂ hb' hc' hpa hpc hl' hr' dil sa' sb' sc'
  · have hG₀' := tdInfiniteLineGraphs_subset_tdClosedFamily hG₀
    rw [mem_tdInfiniteLineGraphs_iff, isTDStandardLineGraph_def] at hG₀
    rcases hG₀ with ⟨R, dir, lp, σ, hI, hB, hS, hE⟩
    have hL' := isTDStandardLineGraph_flip_timeZero
      (isClosedFamily_tdClosedFamily.renaming_mem hG₀' R) hI hB hS hE
      (a := R.toNameEquiv a) (b := R.toNameEquiv b) (c := R.toNameEquiv c)
      (R.actGraph_internal G₀ ▸ ⟨a, ha, rfl⟩) (R.actGraph_internal G₀ ▸ ⟨b, hb, rfl⟩)
      (R.actGraph_internal G₀ ▸ ⟨c, hc, rfl⟩) hpa hpc
      ((actGraph_edge_map_iff R G₀).mpr hl) ((actGraph_edge_map_iff R G₀).mpr hr)
      dil sa' sb' sc'
    rw [← actGraph_flipOrDilateTDVertex R hG₀' ha hb hc hpa hpc hl hr dil sa' sb' sc'] at hL'
    simpa [Renaming.symm_actGraph_actGraph] using isClosedFamily_tdClosedFamily.renaming_mem
      (tdInfiniteLineGraphs_subset_tdClosedFamily (mem_tdInfiniteLineGraphs_iff.mpr hL')) R.symm

/-! ### 2. Time-Dilation Local Rule `tdLocalRule` -/

private noncomputable def tdDiskAct (x : ℤ) (D : CausalGraph ℤ TDPort TDState) :
    CausalGraph ℤ TDPort TDState :=
  @dite _ (D ∈ tdDom x) (Classical.propDecidable _) (fun h ↦
    let hm := mem_tdDom_iff.mp h
    let u := Classical.choose hm.2; let hw1 := Classical.choose_spec hm.2
    let hw2 := Classical.choose_spec hw1.2.2; let hw3 := Classical.choose_spec hw2
    let hw4 := Classical.choose_spec hw3; let hs := Classical.choose_spec hw4
    let huI : u ∈ D.internal := (D.mem_past_iff.mp hw1.1).1
    let su := Classical.choose (tdClosedFamily_state_isSome hm.1 huI)
    let sv := Classical.choose (tdClosedFamily_state_isSome hm.1 hs.2.2.1)
    let sw := Classical.choose (tdClosedFamily_state_isSome hm.1 hs.2.2.2.1)
    flipOrDilateTDVertex hm.1 huI hs.2.2.1 hs.2.2.2.1 hs.1 hs.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
      su.isRed (su.nextCenter sv sw) sv.clearRight sw.clearLeft) (fun _ ↦ D)

private lemma tdDiskAct_eq_flip {x : ℤ} {D : CausalGraph ℤ TDPort TDState}
    (hD : D ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ D.past) (hux : u.pos = x)
    (hv : v ∈ D.internal) (hw : w ∈ D.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ D.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ D.edges)
    {su sv sw : TDState}
    (hsu : D.state u = some su) (hsv : D.state v = some sv) (hsw : D.state w = some sw) :
    tdDiskAct x D =
      flipOrDilateTDVertex hD (D.mem_past_iff.mp huP).1 hv hw hpl hpw hel her
        su.isRed (su.nextCenter sv sw) sv.clearRight sw.clearLeft := by
  have hdom : D ∈ tdDom x :=
    mem_tdDom_iff.mpr ⟨hD, u, huP, hux, v, w, pl, pw, hpl, hpw, hv, hw, hel, her⟩
  have hdm := mem_tdDom_iff.mp hdom
  simp only [tdDiskAct, hdom, ↓reduceDIte]
  set u₀ := Classical.choose hdm.2; set hw1 := Classical.choose_spec hdm.2
  set hw2 := Classical.choose_spec hw1.2.2; set hw3 := Classical.choose_spec hw2
  set hw4 := Classical.choose_spec hw3; set hs := Classical.choose_spec hw4
  have hu₀I : u₀ ∈ D.internal := (D.mem_past_iff.mp hw1.1).1
  obtain ⟨hu_e, hv_e, hw_e, hpl_e, hpw_e⟩ := td_witness_unique hdm.1 hs.1 hpl hu₀I hw1.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2 (D.mem_past_iff.mp huP).1 hux hel her
  have eqSt {a b : Name ℤ} (hp : ∃ s : TDState, D.state a = some s) {sb : TDState}
      (hab : a = b) (hsb : D.state b = some sb) : Classical.choose hp = sb :=
    Option.some.inj ((Classical.choose_spec hp).symm.trans (hab ▸ hsb))
  have hsu_e := eqSt (tdClosedFamily_state_isSome hdm.1 hu₀I) hu_e hsu
  have hsv_e := eqSt (tdClosedFamily_state_isSome hdm.1 hs.2.2.1) hv_e hsv
  have hsw_e := eqSt (tdClosedFamily_state_isSome hdm.1 hs.2.2.2.1) hw_e hsw
  exact flipOrDilateTDVertex_eq_of_eq rfl hu_e hv_e hw_e hpl_e hpw_e
    (congrArg TDState.isRed hsu_e) (by rw [hsu_e, hsv_e, hsw_e])
    (congrArg TDState.clearRight hsv_e) (congrArg TDState.clearLeft hsw_e)

private lemma flipOrDilateTDVertex_inducePos_nbhd {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {x : ℤ} {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    (dilate : Bool) (su' sv' sw' : TDState) :
    let huI := (G.mem_past_iff.mp huP).1
    let D := G.inducePos (tdNbhdPos x G)
    have hd := td_disk_data hG hpl huP hux hv hw hel her
    (flipOrDilateTDVertex hG huI hv hw hpl hpw hel her dilate su' sv' sw').inducePos
        (tdNbhdPos x G) =
      flipOrDilateTDVertex hd.1 (D.mem_past_iff.mp hd.2.2.2.1).1 hd.2.2.2.2.1 hd.2.2.2.2.2.1
        hpl hpw hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 dilate su' sv' sw' ∧
      (flipOrDilateTDVertex hG huI hv hw hpl hpw hel her dilate su' sv' sw').inducePos
        (tdNbhdPos x G)ᶜ = G.inducePos (tdNbhdPos x G)ᶜ := by
  intro huI D hd; rcases hd with ⟨hDmem, hnbhd, _, huDP, hvD, hwD, helD, herD⟩
  let G' := flipOrDilateTDVertex hG huI hv hw hpl hpw hel her dilate su' sv' sw'
  have huL : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∈ Name.liftPos (tdNbhdPos x G) :=
    Name.mem_liftPos_iff.mpr (hnbhd ▸ hux ▸ Or.inl rfl)
  have huLc : (⟨u.time + 1, u.pos⟩ : Name ℤ) ∉ Name.liftPos (tdNbhdPos x G)ᶜ :=
    fun h ↦ Name.mem_liftPos_iff.mp h (Name.mem_liftPos_iff.mp huL)
  have hU : G'.internal ∩ Name.liftPos (tdNbhdPos x G) =
      insert ⟨u.time + 1, u.pos⟩ (D.internal \ {u}) := by
    dsimp only [G']; rw [flipOrDilateTDVertex_internal, Set.insert_inter_of_mem huL,
      ← Set.inter_sdiff_right_comm, ← G.inducePos_internal]
  have hIc : (G'.inducePos (tdNbhdPos x G)ᶜ).internal =
      (G.inducePos (tdNbhdPos x G)ᶜ).internal := by
    rw [CausalGraph.inducePos_internal, CausalGraph.inducePos_internal]; dsimp only [G']
    rw [flipOrDilateTDVertex_internal, Set.insert_inter_of_notMem huLc,
      ← Set.inter_sdiff_right_comm, Set.sdiff_singleton_eq_self]
    intro ⟨_, h⟩; exact Name.mem_liftPos_iff.mp h (hnbhd ▸ hux ▸ Or.inl rfl)
  have hIc_inter := G'.inducePos_internal _ ▸ G.inducePos_internal _ ▸ hIc
  refine ⟨?_, causalGraph_ext_of_internal_edges hIc ?_ fun z hz ↦ ?_⟩
  · change G'.inducePos (tdNbhdPos x G) = _
    rw [CausalGraph.inducePos_def, ← G'.induce_internal_eq_self, G'.induce_induce, hU]
    exact (flipOrDilateTDVertex_eq_induce_of_le hG hDmem (G.inducePos_le _)
      (D.mem_past_iff.mp huDP).1 hvD hwD hpl hpw helD herD dilate su' sv' sw').symm
  · rw [CausalGraph.inducePos_edges, CausalGraph.inducePos_edges, hIc_inter]
    change {e ∈ G'.edges | _} = {e ∈ G.edges | _}; dsimp only [G']
    rw [flipOrDilateTDVertex_edges, hnbhd]; ext e
    simp only [Set.mem_sep_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    have hno {z : Name ℤ} (h : z ∈ G.internal ∩ Name.liftPos {x, v.pos, w.pos}ᶜ)
        (hz : z.pos ∈ ({x, v.pos, w.pos} : Set ℤ)) : False := Name.mem_liftPos_iff.mp h.2 hz
    refine ⟨?_, fun ⟨he, ht⟩ ↦ ⟨Or.inr (Or.inr ⟨he, ?_⟩), ht⟩⟩
    · rintro ⟨rfl | h2 | ⟨he, _⟩, h | h⟩
      · exact (hno h (by simp)).elim
      · exact (hno h (Or.inl hux)).elim
      · by_cases hd' : dilate <;> simp only [hd', ↓reduceIte] at h2 <;> subst h2 <;>
          [exact (hno h (Or.inl hux)).elim; exact (hno h (by simp)).elim]
      · by_cases hd' : dilate <;> simp only [hd', ↓reduceIte] at h2 <;> subst h2 <;>
          [exact (hno h (by simp)).elim; exact (hno h (Or.inl hux)).elim]
      · exact ⟨he, Or.inl h⟩
      · exact ⟨he, Or.inr h⟩
    · rintro (rfl | rfl) <;>
        exact ht.elim (fun h ↦ hno h (Or.inl hux)) (fun h ↦ hno h (by simp))
  · have hzG := G.inducePos_internal _ ▸ (hIc ▸ hz)
    have hzG' := G'.inducePos_internal _ ▸ hz
    rw [G'.inducePos_state_of_mem _ hzG'.1 (Name.mem_liftPos_iff.mp hzG'.2),
      G.inducePos_state_of_mem _ hzG.1 (Name.mem_liftPos_iff.mp hzG.2)]
    dsimp only [G']; rw [flipOrDilateTDVertex_state]
    have hne (a : Name ℤ) (ha : a.pos ∈ ({x, v.pos, w.pos} : Set ℤ)) : z ≠ a :=
      fun h ↦ (hnbhd ▸ Name.mem_liftPos_iff.mp hzG.2) (h ▸ ha)
    simp [hne ⟨u.time + 1, u.pos⟩ (Or.inl hux), hne v (by simp), hne w (by simp),
      hne u (Or.inl hux)]

private lemma tdDiskAct_disk_join_eq {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {su sv sw : TDState}
    (hsu : G.state u = some su) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    let G' := flipOrDilateTDVertex hG (G.mem_past_iff.mp huP).1 hv hw hpl hpw hel her
      su.isRed (su.nextCenter sv sw) sv.clearRight sw.clearLeft
    CausalGraph.Compatible (tdDiskAct x (tdNbhdScheme.disk x G))
        (G.inducePos (tdNbhdScheme.nbhd x G)ᶜ) ∧
      (tdDiskAct x (tdNbhdScheme.disk x G)).join (G.inducePos (tdNbhdScheme.nbhd x G)ᶜ) = G' := by
  have hdom : G ∈ tdNbhdScheme.dom x :=
    mem_tdNbhdScheme_dom_iff.mpr
      (mem_tdDom_iff.mpr ⟨hG, u, huP, hux, v, w, pl, pw, hpl, hpw, hv, hw, hel, her⟩)
  have hDmem := tdNbhdScheme.disk_mem_family hdom; have hle := tdNbhdScheme.disk_le x G
  rw [NeighbourhoodScheme.disk_def, tdNbhdScheme_nbhd_apply] at hDmem hle ⊢
  obtain ⟨_, _, _, huDP, hvD, hwD, helD, herD⟩ := td_disk_data hG hpl huP hux hv hw hel her
  rw [tdDiskAct_eq_flip hDmem hpl hpw huDP hux hvD hwD helD herD
    ((CausalGraph.state_eq_of_le hle (CausalGraph.mem_past_iff.mp huDP).1).trans hsu)
    ((CausalGraph.state_eq_of_le hle hvD).trans hsv)
    ((CausalGraph.state_eq_of_le hle hwD).trans hsw)]
  have hsplit := flipOrDilateTDVertex_inducePos_nbhd hG hpl hpw huP hux hv hw hel her
    su.isRed (su.nextCenter sv sw) sv.clearRight sw.clearLeft
  dsimp only at hsplit; rw [← hsplit.2, ← hsplit.1]; exact CausalGraph.split_inducePos _ _

private lemma tdDom_states {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdNbhdScheme.dom x) :
    G ∈ tdClosedFamily ∧ ∃ (u v w : Name ℤ) (pl pw : TDPort),
      pl.isLeft = true ∧ pw.isLeft = true ∧ u ∈ G.past ∧ u.pos = x ∧
      v ∈ G.internal ∧ w ∈ G.internal ∧
      (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges ∧ (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges ∧
      ∃ su sv sw : TDState,
        G.state u = some su ∧ G.state v = some sv ∧ G.state w = some sw := by
  rw [mem_tdNbhdScheme_dom_iff, mem_tdDom_iff] at hG
  rcases hG with ⟨hGS, u, huP, hux, v, w, pl, pw, hpl, hpw, hv, hw, hel, her⟩
  obtain ⟨su, hsu⟩ := tdClosedFamily_state_isSome hGS (G.mem_past_iff.mp huP).1
  obtain ⟨sv, hsv⟩ := tdClosedFamily_state_isSome hGS hv
  obtain ⟨sw, hsw⟩ := tdClosedFamily_state_isSome hGS hw
  exact ⟨hGS, u, v, w, pl, pw, hpl, hpw, huP, hux, hv, hw, hel, her, su, sv, sw, hsu, hsv, hsw⟩

private lemma tdDiskAct_compat_mem {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdNbhdScheme.dom x) :
    CausalGraph.Compatible (tdDiskAct x (tdNbhdScheme.disk x G))
        (G.inducePos (tdNbhdScheme.nbhd x G)ᶜ) ∧
      (tdDiskAct x (tdNbhdScheme.disk x G)).join (G.inducePos (tdNbhdScheme.nbhd x G)ᶜ) ∈
        tdClosedFamily := by
  obtain ⟨hGS, _, _, _, _, _, hpl, hpw, huP, hux, hv, hw, hel, her, _, _, _, hsu, hsv, hsw⟩ :=
    tdDom_states hG
  obtain ⟨hc, heq⟩ := tdDiskAct_disk_join_eq hGS hpl hpw huP hux hv hw hel her hsu hsv hsw
  exact ⟨hc, heq ▸ flipOrDilateTDVertex_mem_tdClosedFamily hGS (G.mem_past_iff.mp huP).1 hv hw
    hpl hpw hel her _ _ _ _⟩

private lemma tdDiskAct_border {x : ℤ} {D : CausalGraph ℤ TDPort TDState}
    (hD : D ∈ tdNbhdScheme.diskSet x) : (tdDiskAct x D).border = D.border := by
  rw [NeighbourhoodScheme.mem_diskSet_iff] at hD; obtain ⟨G, hG, rfl⟩ := hD
  obtain ⟨hDS, _, _, _, _, _, hpl, hpw, huP, hux, hv, hw, hel, her, _, _, _, hsu, hsv, hsw⟩ :=
    tdDom_states (tdNbhdScheme.disk_mem_dom hG)
  rw [tdDiskAct_eq_flip hDS hpl hpw huP hux hv hw hel her hsu hsv hsw,
    flipOrDilateTDVertex_border]

private lemma tdDiskAct_ren {x : ℤ} {D : CausalGraph ℤ TDPort TDState}
    (hD : D ∈ tdNbhdScheme.diskSet x) (R : Renaming ℤ) :
    tdDiskAct (R.posEquiv x) (R.actGraph D) = R.actGraph (tdDiskAct x D) := by
  rw [NeighbourhoodScheme.mem_diskSet_iff] at hD; obtain ⟨G, hG, rfl⟩ := hD
  obtain ⟨hDS, u, v, w, pl, pw, hpl, hpw, huP, hux, hv, hw, hel, her, su, sv, sw,
    hsu, hsv, hsw⟩ := tdDom_states (tdNbhdScheme.disk_mem_dom hG)
  have hRDS := isClosedFamily_tdClosedFamily.renaming_mem hDS R
  rw [tdDiskAct_eq_flip hRDS hpl hpw (R.past_actGraph _ ▸ ⟨u, huP, rfl⟩) (by simp [hux])
      (R.actGraph_internal _ ▸ ⟨_, hv, rfl⟩) (R.actGraph_internal _ ▸ ⟨_, hw, rfl⟩)
      ((actGraph_edge_map_iff R _).mpr hel) ((actGraph_edge_map_iff R _).mpr her)
      (su := su) (sv := sv) (sw := sw)
      (by simp [R.actGraph_state, hsu]) (by simp [R.actGraph_state, hsv])
      (by simp [R.actGraph_state, hsw]),
    tdDiskAct_eq_flip hDS hpl hpw huP hux hv hw hel her hsu hsv hsw, actGraph_flipOrDilateTDVertex]

/-- Time-dilation local rule extending the two-port particle-system rule to `.normal`, `.green`,
and `.red` states. -/
noncomputable def tdLocalRule : LocalRule tdNbhdScheme :=
  LocalRule.ofDiskAction (N := tdNbhdScheme) tdDiskAct
    (fun h ↦ (tdDiskAct_compat_mem h).1) (fun h ↦ (tdDiskAct_compat_mem h).2)
    tdDiskAct_border tdDiskAct_ren

/-- Direct global evaluation of `tdLocalRule x G` on any graph `G ∈ tdClosedFamily` admitting a
past vertex `u` at position `x` with internal neighbours `v, w`. -/
theorem tdLocalRule_apply_of_mem_dom {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {su sv sw : TDState}
    (hsu : G.state u = some su) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    tdLocalRule x G =
      flipOrDilateTDVertex hG (G.mem_past_iff.mp huP).1 hv hw hpl hpw hel her
        su.isRed (su.nextCenter sv sw) sv.clearRight sw.clearLeft := by
  have hdom : G ∈ tdNbhdScheme.dom x :=
    mem_tdNbhdScheme_dom_iff.mpr
      (mem_tdDom_iff.mpr ⟨hG, u, huP, hux, v, w, pl, pw, hpl, hpw, hv, hw, hel, her⟩)
  rw [tdLocalRule.apply_of_mem_dom hdom, tdLocalRule,
    LocalRule.ofDiskAction_apply_of_mem_diskSet tdDiskAct
      (fun h ↦ (tdDiskAct_compat_mem h).1) (fun h ↦ (tdDiskAct_compat_mem h).2)
      tdDiskAct_border tdDiskAct_ren (tdNbhdScheme.disk_mem_diskSet hdom)]
  exact (tdDiskAct_disk_join_eq hG hpl hpw huP hux hv hw hel her hsu hsv hsw).2

/-- `tdLocalRule` preserves internal spatial positions (`LocalRule.PreservesInternalPositions`). -/
theorem tdLocalRule_preservesInternalPositions : tdLocalRule.PreservesInternalPositions := by
  rw [LocalRule.preservesInternalPositions_def]; intro x G hG
  obtain ⟨hDS, u, v, w, pl, pw, hpl, hpw, huP, hux, hv, hw, hel, her, su, sv, sw,
    hsu, hsv, hsw⟩ := tdDom_states (tdNbhdScheme.disk_mem_dom hG)
  rw [tdLocalRule_apply_of_mem_dom hDS hpl hpw huP hux hv hw hel her hsu hsv hsw,
    flipOrDilateTDVertex_internal]
  intro y hy; obtain ⟨t, ht⟩ := Name.mem_posSet_iff.mp hy; rw [Name.mem_posSet_iff]
  by_cases htu : (⟨t, y⟩ : Name ℤ) = u
  · exact ⟨u.time + 1, Or.inl (congrArg Name.pos htu ▸ rfl)⟩
  · exact ⟨t, Or.inr ⟨ht, htu⟩⟩

/-- Componentwise description of `tdLocalRule x G` (internal vertices, border, edges, and the
updated states of `u'`, `v`, and `w`). -/
theorem tdLocalRule_apply_disk_parts {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {su sv sw : TDState}
    (hsu : G.state u = some su) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (tdLocalRule x G).internal = insert u' (G.internal \ {u}) ∧
      (tdLocalRule x G).border = G.border ∧
      (tdLocalRule x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert
        (if su.isRed then (⟨u', .r⟩, ⟨w, .l'⟩) else (⟨w, .l⟩, ⟨u', .r⟩))
        (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)})) ∧
      (tdLocalRule x G).state u' = some (su.nextCenter sv sw) ∧
      (tdLocalRule x G).state v = some sv.clearRight ∧
      (tdLocalRule x G).state w = some sw.clearLeft := by
  obtain ⟨_, _, _, _, hvu', hwu', hvw⟩ :=
    tdFlip_basics hG (G.mem_past_iff.mp huP).1 hv hw hpl hpw hel her
  rw [tdLocalRule_apply_of_mem_dom hG hpl hpw huP hux hv hw hel her hsu hsv hsw]
  refine ⟨flipOrDilateTDVertex_internal .., flipOrDilateTDVertex_border ..,
    flipOrDilateTDVertex_edges .., ?_, ?_, ?_⟩ <;> rw [flipOrDilateTDVertex_state]
  · simp
  · simp [hvu']
  · simp [hwu', hvw.symm]

/-- When `u` is `.red`, `tdLocalRule x G` flips `u'` to `.green`, destroys incoming particles on
`v, w`, and creates the anomalous forward edge `(⟨u', .r⟩, ⟨w, .l'⟩)`. -/
theorem tdLocalRule_apply_red {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {sv sw : TDState}
    (hsu : G.state u = some .red) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (tdLocalRule x G).internal = insert u' (G.internal \ {u}) ∧
      (tdLocalRule x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨u', .r⟩, ⟨w, .l'⟩)
        (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)})) ∧
      (tdLocalRule x G).state u' = some .green ∧
      (tdLocalRule x G).state v = some sv.clearRight ∧
      (tdLocalRule x G).state w = some sw.clearLeft := by
  have h := tdLocalRule_apply_disk_parts hG hpl hpw huP hux hv hw hel her hsu hsv hsw
  simp only [TDState.isRed_red, TDState.nextCenter_red, ↓reduceIte] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- When `u` is `.green`, `tdLocalRule x G` flips `u'` to `.red`, destroys incoming particles on
`v, w`, and restores `(⟨w, .l⟩, ⟨u', .r⟩)`. -/
theorem tdLocalRule_apply_green {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {sv sw : TDState}
    (hsu : G.state u = some .green) (hsv : G.state v = some sv) (hsw : G.state w = some sw) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (tdLocalRule x G).internal = insert u' (G.internal \ {u}) ∧
      (tdLocalRule x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
        (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)})) ∧
      (tdLocalRule x G).state u' = some .red ∧
      (tdLocalRule x G).state v = some sv.clearRight ∧
      (tdLocalRule x G).state w = some sw.clearLeft := by
  have h := tdLocalRule_apply_disk_parts hG hpl hpw huP hux hv hw hel her hsu hsv hsw
  simp only [TDState.isRed_green, TDState.nextCenter_green, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- When `u` has normal state `.normal p`, `tdLocalRule x G` shifts `(sw.leftParticle,
sv.rightParticle)` into `u'`, clears those halves on `v, w`, and flips both edges. -/
theorem tdLocalRule_apply_normal {x : ℤ} {G : CausalGraph ℤ TDPort TDState}
    (hG : G ∈ tdClosedFamily) {u v w : Name ℤ} {pl pw : TDPort}
    (hpl : pl.isLeft = true) (hpw : pw.isLeft = true) (huP : u ∈ G.past) (hux : u.pos = x)
    (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, pl⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, pw⟩) ∈ G.edges)
    {p : ParticleState} {sv sw : TDState}
    (hsu : G.state u = some (.normal p)) (hsv : G.state v = some sv)
    (hsw : G.state w = some sw) :
    let u' : Name ℤ := ⟨u.time + 1, u.pos⟩
    (tdLocalRule x G).internal = insert u' (G.internal \ {u}) ∧
      (tdLocalRule x G).edges = insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
        (G.edges \ {(⟨u, pl⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, pw⟩)})) ∧
      (tdLocalRule x G).state u' = some (.normal (sw.leftParticle, sv.rightParticle)) ∧
      (tdLocalRule x G).state v = some sv.clearRight ∧
      (tdLocalRule x G).state w = some sw.clearLeft := by
  have h := tdLocalRule_apply_disk_parts hG hpl hpw huP hux hv hw hel her hsu hsv hsw
  rcases p with ⟨ul, ur⟩
  simp only [TDState.isRed_normal, TDState.nextCenter_normal, Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2609_25188
