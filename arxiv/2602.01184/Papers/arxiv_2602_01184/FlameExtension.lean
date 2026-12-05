/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "Well-order
   a flame", arXiv:2602.01184v1, https://arxiv.org/abs/2602.01184. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01184.ContractSet
public import Papers.arxiv_2602_01184.TightCharacterization

/-!
# Super-Fillability of Tight Sets and Single-Edge Flame Extension

Proves that whenever a directed edge `e` enters the largest `v`-tight set
`maxTightIn G r (Set.univ \ {e}) v` of an `r`-rooted directed multigraph `G` with `v ≠ r`, that
vertex set is `r`-fillable in the full digraph `G` (`isFillable_maxTightIn_sdiff_singleton`), and
deduces that inserting a single edge `e ∉ F` from `inCut G Set.univ (maxTightIn G r F v)` into an
`r`-flame `F` preserves the flame property (`IsFlameIn.insert_of_mem_inCut_maxTightIn`).

## Main declarations

- **Super-fillability under incoming edge restoration**:
  `isFillable_maxTightIn_sdiff_singleton`.
- **Restriction invariance and single-edge flame extension**:
  `maxTightIn_restrict_insert_sdiff`,
  `IsFlameIn.insert_of_mem_inCut_maxTightIn`.

## Source correspondence

`Well-order_a_flame.tex` (`arXiv:2602.01184v1`, Section 3,
lines 581–632):
- Corollary `\label{cor: superfillable}` (lines 581–614):
  `isFillable_maxTightIn_sdiff_singleton`.
- Corollary `\label{cor: insert one}` (lines 616–632):
  `maxTightIn_restrict_insert_sdiff`,
  `IsFlameIn.insert_of_mem_inCut_maxTightIn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_01184

open DirectedMultigraph TauCeti TauCeti.ArrowWalk

/-! ### 1. Super-Fillability of Largest Tight Sets Under Edge Restoration -/

section SuperFillable

universe u v

private lemma src_mem_of_terminalSegment_eq {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {U : Set V} {r v : V}
    {q : ArrowWalk G.ArrowHom r v} {f₁ f₂ a : E}
    (heq : f₁ = f₂) (hf₁ : f₁ ∈ edgeSet q) (hf₂ : f₂ ∈ edgeSet q)
    (hstay : ∀ x ∈ (terminalSegment q f₂ hf₂).vertices, x ≠ G.src f₂ → x ∈ U)
    (ha : a ∈ edgeSet (terminalSegment q f₁ hf₁)) (hne : G.src a ≠ G.src f₁) :
    G.src a ∈ U := by
  subst heq
  exact hstay _ (src_mem_vertices_of_mem_edgeSet ha) hne

private lemma mem_initialSegment_of_eq {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {s t : V} (p : ArrowWalk G.ArrowHom s t)
    {e f : E} (hef : e = f) (hf : f ∈ edgeSet p) :
    e ∈ edgeSet (initialSegment p f hf) := by
  subst hef; exact mem_edgeSet_initialSegment p _ _

private lemma isCoverable_contractSet_sdiff_of_isTightIn {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r v : V} {T : Set V} {e : E}
    (hrT : r ∉ T) (hvT : v ∈ T) (he : e ∈ inCut G Set.univ T)
    (hT_tight : IsTightIn G r (Set.univ \ {e}) v T)
    (hcov_res : IsCoverable (restrict G (Set.univ \ {e})) r v
      (inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v)) :
    IsCoverable (contractSet G T v) ⟨r, Or.inl hrT⟩ ⟨v, Or.inr rfl⟩
      (inEdgesAt (contractSet G T v) Set.univ ⟨v, Or.inr rfl⟩ \
        {⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩}) := by
  classical
  let G' := contractSet G T v
  let r' : ContractVert T v := ⟨r, Or.inl hrT⟩
  let v' : ContractVert T v := ⟨v, Or.inr rfl⟩
  let e' : {a : E // ¬ (G.src a ∈ T ∧ G.tgt a ∈ T)} := ⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩
  obtain ⟨-, Ps_res, hP_res, hdisj_res, hcov_Ps⟩ := isCoverable_iff.mp hcov_res
  let Ps_G := mapRestrict '' Ps_res
  have hP_G : ∀ p ∈ Ps_G, p.IsPath ∧ edgeSet p ⊆ Set.univ \ {e} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨isPath_mapRestrict.mpr (hP_res p hp), edgeSet_mapRestrict_subset p⟩
  have hdisj_G : Ps_G.Pairwise (fun p q ↦ Disjoint (edgeSet p) (edgeSet q)) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
    rw [disjoint_edgeSet_mapRestrict_iff]
    exact hdisj_res hp₁ hp₂ fun h ↦ hne (congrArg _ h)
  have hcov_G : inEdgesAt G (Set.univ \ {e}) v ⊆ ⋃ p ∈ Ps_G, edgeSet p := by
    rintro a ⟨ha_mem, ha_tgt⟩
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp
      (hcov_Ps (⟨Set.mem_univ _, ha_tgt⟩ :
        (⟨a, ha_mem⟩ : ↥(Set.univ \ {e})) ∈
          inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v))
    refine Set.mem_iUnion₂.mpr ⟨mapRestrict p, ⟨p, hp, rfl⟩, ?_⟩
    rw [edgeSet_mapRestrict]; exact ⟨⟨a, ha_mem⟩, hap, rfl⟩
  have htrans := (isTightIn_iff.mp hT_tight).2.2 Ps_G hP_G hdisj_G hcov_G
  have hex_p : ∀ p : Ps_G, ∃ (f : E) (hf : f ∈ edgeSet p.1),
      f ∈ inCut G Set.univ T ∧
        ∀ x ∈ (initialSegment p.1 f hf).vertices, x ≠ G.tgt f → x ∉ T :=
    fun p ↦ by
      obtain ⟨f, hf, hfcut, hstay, -⟩ :=
        isPath_exists_first_inCut_edge (hP_G p.1 p.2).1 hrT hvT
      exact ⟨f, hf, hfcut, hstay⟩
  let plift : Ps_G → ArrowWalk G'.ArrowHom r' v' := fun p ↦
    liftInitialToContractSet hrT p.1 (hP_G p.1 p.2).1 (hex_p p).choose
      (hex_p p).choose_spec.choose (hex_p p).choose_spec.choose_spec.1
      (hex_p p).choose_spec.choose_spec.2
  have hplift_edge : ∀ p : Ps_G, Subtype.val '' edgeSet (plift p) =
      edgeSet (initialSegment p.1 (hex_p p).choose (hex_p p).choose_spec.choose) := fun p ↦
    edgeSet_liftInitialToContractSet hrT p.1 (hP_G p.1 p.2).1 _ _ _ _
  rw [isCoverable_iff]
  refine ⟨Set.sdiff_subset, Set.range plift, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact isPath_liftInitialToContractSet hrT hvT p.1 (hP_G p.1 p.2).1 _ _ _ _
  · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have ha₁' : a.1 ∈ Subtype.val '' edgeSet (plift p₁) := ⟨a, ha₁, rfl⟩
    have ha₂' : a.1 ∈ Subtype.val '' edgeSet (plift p₂) := ⟨a, ha₂, rfl⟩
    rw [hplift_edge] at ha₁' ha₂'
    exact Set.disjoint_left.mp (hdisj_G p₁.2 p₂.2 fun h ↦ hne (congrArg plift (Subtype.ext h)))
      (initialSegment_edgeSet_subset _ _ _ ha₁')
      (initialSegment_edgeSet_subset _ _ _ ha₂')
  · rintro a' ⟨ha'_in, ha'_ne⟩
    have ha'_cut : a'.1 ∈ inCut G Set.univ T := by
      rw [← inEdgesAt_contractSet_image_of_mem G hvT]; exact ⟨a', ha'_in, rfl⟩
    have ha'_sdiff : a'.1 ∈ inCut G (Set.univ \ {e}) T :=
      ⟨⟨Set.mem_univ _, fun h ↦ ha'_ne (Subtype.ext h)⟩, ha'_cut.2⟩
    obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ((isTransversal_iff.mp htrans).1 ha'_sdiff)
    have hfp : a'.1 = (hex_p ⟨p, hp⟩).choose := by
      obtain ⟨_, -, huniq⟩ := (isTransversal_iff.mp htrans).2 p hp
      have hlast_in : (hex_p ⟨p, hp⟩).choose ∈ inCut G (Set.univ \ {e}) T :=
        ⟨⟨Set.mem_univ _, fun heq ↦ ((hP_G p hp).2 (hex_p ⟨p, hp⟩).choose_spec.choose).2 heq⟩,
          (hex_p ⟨p, hp⟩).choose_spec.choose_spec.1.2⟩
      exact (huniq a'.1 ⟨hap, ha'_sdiff⟩).trans
        (huniq (hex_p ⟨p, hp⟩).choose ⟨(hex_p ⟨p, hp⟩).choose_spec.choose, hlast_in⟩).symm
    have him : a'.1 ∈ Subtype.val '' edgeSet (plift ⟨p, hp⟩) := by
      rw [hplift_edge ⟨p, hp⟩, hfp]
      exact mem_edgeSet_initialSegment _ _ _
    obtain ⟨b', hb', hba⟩ := him
    exact Set.mem_iUnion₂.mpr ⟨plift ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, Subtype.ext hba ▸ hb'⟩

private lemma isTightIn_preimage_contractSet_sdiff {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r v : V} {T : Set V} {e : E}
    (hrT : r ∉ T) (hvT : v ∈ T) (he : e ∈ inCut G Set.univ T)
    (hT_tight : IsTightIn G r (Set.univ \ {e}) v T)
    {T' : Set (ContractVert T v)}
    (hT'_tight : IsTightIn (contractSet G T v) ⟨r, Or.inl hrT⟩
      (Set.univ \ {⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩}) ⟨v, Or.inr rfl⟩ T')
    (hv'T' : ⟨v, Or.inr rfl⟩ ∈ T') (hr'T' : ⟨r, Or.inl hrT⟩ ∉ T')
    (hsrc_mem : (contractSet G T v).src ⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩ ∈ T') :
    IsTightIn G r (Set.univ \ {e}) v (contractMap T v ⁻¹' T') := by
  classical
  let G' := contractSet G T v
  let r' : ContractVert T v := ⟨r, Or.inl hrT⟩
  let v' : ContractVert T v := ⟨v, Or.inr rfl⟩
  let e' : {a : E // ¬ (G.src a ∈ T ∧ G.tgt a ∈ T)} := ⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩
  let T'' : Set V := contractMap T v ⁻¹' T'
  have hT_sub_T'' : T ⊆ T'' := fun x hx ↦ by
    rw [Set.mem_preimage, contractMap_mem v hx]; exact hv'T'
  have huT'' : G.src e ∈ T'' := hsrc_mem
  have hrT'' : r ∉ T'' := fun hr_mem ↦ by
    have hcm : contractMap T v r ∈ T' := hr_mem
    rw [contractMap_notMem v hrT] at hcm
    exact hr'T' hcm
  have hvT'' : v ∈ T'' := hT_sub_T'' hvT
  rw [isTightIn_iff]
  refine ⟨hvT'', hrT'', fun Qs hQ hQdisj hQcov ↦ ?_⟩
  have htrans_T := (isTightIn_iff.mp hT_tight).2.2 Qs hQ hQdisj hQcov
  have hex_q : ∀ q : Qs, ∃ (f : E) (hf : f ∈ edgeSet q.1),
      f ∈ inCut G Set.univ T ∧
        ∀ x ∈ (initialSegment q.1 f hf).vertices, x ≠ G.tgt f → x ∉ T :=
    fun q ↦ by
      obtain ⟨f, hf, hfcut, hstay, -⟩ :=
        isPath_exists_first_inCut_edge (hQ q.1 q.2).1 hrT hvT
      exact ⟨f, hf, hfcut, hstay⟩
  let qlift : Qs → ArrowWalk G'.ArrowHom r' v' := fun q ↦
    liftInitialToContractSet hrT q.1 (hQ q.1 q.2).1 (hex_q q).choose
      (hex_q q).choose_spec.choose (hex_q q).choose_spec.choose_spec.1
      (hex_q q).choose_spec.choose_spec.2
  have hqlift_edge : ∀ q : Qs, Subtype.val '' edgeSet (qlift q) =
      edgeSet (initialSegment q.1 (hex_q q).choose (hex_q q).choose_spec.choose) := fun q ↦
    edgeSet_liftInitialToContractSet hrT q.1 (hQ q.1 q.2).1 _ _ _ _
  have hQ'_sub : ∀ q' ∈ Set.range qlift,
      q'.IsPath ∧ edgeSet q' ⊆ Set.univ \ {e'} := by
    rintro _ ⟨q, rfl⟩
    refine ⟨isPath_liftInitialToContractSet hrT hvT q.1 (hQ q.1 q.2).1 _ _ _ _,
      fun a' ha' ↦ ⟨Set.mem_univ _, fun hae' ↦ ?_⟩⟩
    have hmem : e ∈ Subtype.val '' edgeSet (qlift q) := ⟨a', ha', congrArg Subtype.val hae'⟩
    rw [hqlift_edge] at hmem
    exact ((hQ q.1 q.2).2 (initialSegment_edgeSet_subset _ _ _ hmem)).2 rfl
  have hQ'disj :
      (Set.range qlift).Pairwise (fun q₁' q₂' ↦ Disjoint (edgeSet q₁') (edgeSet q₂')) := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro a' ha₁' ha₂'
    have ha₁ : a'.1 ∈ Subtype.val '' edgeSet (qlift q₁) := ⟨a', ha₁', rfl⟩
    have ha₂ : a'.1 ∈ Subtype.val '' edgeSet (qlift q₂) := ⟨a', ha₂', rfl⟩
    rw [hqlift_edge] at ha₁ ha₂
    exact Set.disjoint_left.mp (hQdisj q₁.2 q₂.2 fun h ↦ hne (congrArg qlift (Subtype.ext h)))
      (initialSegment_edgeSet_subset _ _ _ ha₁)
      (initialSegment_edgeSet_subset _ _ _ ha₂)
  have hQ'cov : inEdgesAt G' (Set.univ \ {e'}) v' ⊆ ⋃ q' ∈ Set.range qlift, edgeSet q' := by
    rintro a' ⟨⟨_, hae'⟩, hat'⟩
    have ha'_cut : a'.1 ∈ inCut G Set.univ T := by
      rw [← inEdgesAt_contractSet_image_of_mem G hvT]; exact ⟨a', ⟨Set.mem_univ _, hat'⟩, rfl⟩
    have ha'_sdiff : a'.1 ∈ inCut G (Set.univ \ {e}) T :=
      ⟨⟨Set.mem_univ _, fun h ↦ hae' (Subtype.ext h)⟩, ha'_cut.2⟩
    obtain ⟨q, hq, haq⟩ := Set.mem_iUnion₂.mp ((isTransversal_iff.mp htrans_T).1 ha'_sdiff)
    have hfq : a'.1 = (hex_q ⟨q, hq⟩).choose := by
      obtain ⟨_, -, huniq⟩ := (isTransversal_iff.mp htrans_T).2 q hq
      have hlast_in : (hex_q ⟨q, hq⟩).choose ∈ inCut G (Set.univ \ {e}) T :=
        ⟨⟨Set.mem_univ _, fun heq ↦ ((hQ q hq).2 (hex_q ⟨q, hq⟩).choose_spec.choose).2 heq⟩,
          (hex_q ⟨q, hq⟩).choose_spec.choose_spec.1.2⟩
      exact (huniq a'.1 ⟨haq, ha'_sdiff⟩).trans
        (huniq (hex_q ⟨q, hq⟩).choose ⟨(hex_q ⟨q, hq⟩).choose_spec.choose, hlast_in⟩).symm
    have him : a'.1 ∈ Subtype.val '' edgeSet (qlift ⟨q, hq⟩) := by
      rw [hqlift_edge ⟨q, hq⟩, hfq]
      exact mem_edgeSet_initialSegment _ _ _
    obtain ⟨b', hb', hba⟩ := him
    exact Set.mem_iUnion₂.mpr ⟨qlift ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, Subtype.ext hba ▸ hb'⟩
  have htrans_T' := (isTightIn_iff.mp hT'_tight).2.2 (Set.range qlift) hQ'_sub hQ'disj hQ'cov
  rw [inCut_sdiff_singleton_of_src_mem hsrc_mem] at htrans_T'
  rw [inCut_sdiff_singleton_of_src_mem huT'']
  have hcut_im := inCut_contractSet_image G T v hv'T' (X := T')
  rw [isTransversal_iff] at htrans_T' ⊢
  refine ⟨fun g hg ↦ ?_, fun q hq ↦ ?_⟩
  · have hg' : g ∈ Subtype.val '' inCut G' Set.univ T' := by rw [hcut_im]; exact hg
    obtain ⟨g', hg'cut, rfl⟩ := hg'
    obtain ⟨_, ⟨q, rfl⟩, hgq'⟩ := Set.mem_iUnion₂.mp (htrans_T'.1 hg'cut)
    have him : g'.1 ∈ Subtype.val '' edgeSet (qlift q) := ⟨g', hgq', rfl⟩
    rw [hqlift_edge] at him
    exact Set.mem_iUnion₂.mpr ⟨q.1, q.2, initialSegment_edgeSet_subset _ _ _ him⟩
  · obtain ⟨f_l, hf_l, hfl_cut, hfl_stay, -⟩ := exists_last_inCut_edge q hrT hvT
    have hfq_eq : (hex_q ⟨q, hq⟩).choose = f_l := by
      obtain ⟨_, -, huniq⟩ := (isTransversal_iff.mp htrans_T).2 q hq
      have h1 : (hex_q ⟨q, hq⟩).choose ∈ inCut G (Set.univ \ {e}) T :=
        ⟨⟨Set.mem_univ _, fun heq ↦
            ((hQ q hq).2 (hex_q ⟨q, hq⟩).choose_spec.choose).2 heq⟩,
          (hex_q ⟨q, hq⟩).choose_spec.choose_spec.1.2⟩
      have h2 : f_l ∈ inCut G (Set.univ \ {e}) T :=
        ⟨⟨Set.mem_univ _, fun heq ↦ ((hQ q hq).2 hf_l).2 heq⟩, hfl_cut.2⟩
      exact (huniq _ ⟨(hex_q ⟨q, hq⟩).choose_spec.choose, h1⟩).trans
        (huniq _ ⟨hf_l, h2⟩).symm
    obtain ⟨g', ⟨hg'q, hg'cut⟩, huniq'⟩ := htrans_T'.2 (qlift ⟨q, hq⟩) ⟨⟨q, hq⟩, rfl⟩
    have hg_init : g'.1 ∈
        edgeSet (initialSegment q (hex_q ⟨q, hq⟩).choose
          (hex_q ⟨q, hq⟩).choose_spec.choose) := by
      rw [← hqlift_edge ⟨q, hq⟩]; exact ⟨g', hg'q, rfl⟩
    have hg_q := initialSegment_edgeSet_subset _ _ _ hg_init
    have hg_cut : g'.1 ∈ inCut G Set.univ T'' := by
      rw [← hcut_im]; exact ⟨g', hg'cut, rfl⟩
    refine ⟨g'.1, ⟨hg_q, hg_cut⟩, fun a ⟨haq, hacut⟩ ↦ ?_⟩
    have ha_init : a ∈
        edgeSet (initialSegment q (hex_q ⟨q, hq⟩).choose
          (hex_q ⟨q, hq⟩).choose_spec.choose) := by
      have ha_split := (initialSegment_edgeSet_union_terminalSegment
        (hQ q hq).1 (hex_q ⟨q, hq⟩).choose (hex_q ⟨q, hq⟩).choose_spec.choose).symm ▸ haq
      rcases ha_split with h1 | h2
      · exact h1
      · have ha_src : G.src a = G.src (hex_q ⟨q, hq⟩).choose := by_contra fun hne ↦ by
          have hsrc_T : G.src a ∈ T :=
            src_mem_of_terminalSegment_eq hfq_eq _ hf_l hfl_stay h2 hne
          exact hacut.2.1 (hT_sub_T'' hsrc_T)
        have ha_eq : a = (hex_q ⟨q, hq⟩).choose :=
          src_inj_on_isPath (hQ q hq).1 haq (hex_q ⟨q, hq⟩).choose_spec.choose ha_src
        exact mem_initialSegment_of_eq q ha_eq (hex_q ⟨q, hq⟩).choose_spec.choose
    rw [← hqlift_edge ⟨q, hq⟩] at ha_init
    obtain ⟨a', ha'q, ha'_val⟩ := ha_init
    have ha'cut : a' ∈ inCut G' Set.univ T' := by
      have ha_im : a ∈ Subtype.val '' inCut G' Set.univ T' := by rw [hcut_im]; exact hacut
      obtain ⟨b', hb'cut, hba⟩ := ha_im
      exact (Subtype.ext (ha'_val.trans hba.symm) : a' = b') ▸ hb'cut
    exact ha'_val.symm.trans (congrArg Subtype.val (huniq' a' ⟨ha'q, ha'cut⟩))

/-- In an `r`-rooted directed multigraph `G`, if `v ≠ r` and an edge `e` belongs to
`inCut G Set.univ (maxTightIn G r (Set.univ \ {e}) v)`, then `maxTightIn G r (Set.univ \ {e}) v`
is `r`-fillable in `G`. -/
theorem isFillable_maxTightIn_sdiff_singleton {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} (hr : G.IsRooted r) (hv : v ≠ r) {e : E}
    (he : e ∈ inCut G Set.univ (maxTightIn G r (Set.univ \ {e}) v)) :
    IsFillable G r (maxTightIn G r (Set.univ \ {e}) v) := by
  classical
  let T := maxTightIn G r (Set.univ \ {e}) v
  by_cases hcov_res : IsCoverable (restrict G (Set.univ \ {e})) r v
      (inEdgesAt (restrict G (Set.univ \ {e})) Set.univ v)
  · by_contra hnot_fill
    have hrT : r ∉ T := root_notMem_maxTightIn G r _ v
    have hvT : v ∈ T := mem_maxTightIn_self G r _ hv
    have hT_tight : IsTightIn G r (Set.univ \ {e}) v T := isTightIn_maxTightIn G r _ hv
    let G' := contractSet G T v
    let r' : ContractVert T v := ⟨r, Or.inl hrT⟩
    let v' : ContractVert T v := ⟨v, Or.inr rfl⟩
    have hr' : G'.IsRooted r' := isRooted_contractSet hr hrT hvT
    have hv' : v' ≠ r' := fun h ↦ hv (congrArg Subtype.val h)
    let e' : {a : E // ¬ (G.src a ∈ T ∧ G.tgt a ∈ T)} := ⟨e, fun ⟨hs, _⟩ ↦ he.2.1 hs⟩
    have he'_in : e' ∈ inEdgesAt G' Set.univ v' :=
      ⟨Set.mem_univ _, contractMap_mem v he.2.2⟩
    have hnot_cov' : ¬ IsCoverable G' r' v' (inEdgesAt G' Set.univ v') := fun hcov' ↦
      hnot_fill (isFillable_of_isCoverable_contractSet hrT hvT hcov')
    have hcov_sdiff' : IsCoverable G' r' v' (inEdgesAt G' Set.univ v' \ {e'}) :=
      isCoverable_contractSet_sdiff_of_isTightIn hrT hvT he hT_tight hcov_res
    have hsrc_mem := (not_isCoverable_inEdgesAt_iff_src_mem_maxTightIn G' hv' he'_in
      hcov_sdiff').mp hnot_cov'
    let T' := maxTightIn G' r' (Set.univ \ {e'}) v'
    have hT'_tight : IsTightIn G' r' (Set.univ \ {e'}) v' T' := isTightIn_maxTightIn G' r' _ hv'
    have hv'T' : v' ∈ T' := mem_maxTightIn_self G' r' _ hv'
    have hr'T' : r' ∉ T' := root_notMem_maxTightIn G' r' _ v'
    have hT''_tight : IsTightIn G r (Set.univ \ {e}) v (contractMap T v ⁻¹' T') :=
      isTightIn_preimage_contractSet_sdiff hrT hvT he hT_tight hT'_tight hv'T' hr'T' hsrc_mem
    exact he.2.1 (subset_maxTightIn hT''_tight hsrc_mem)
  · have hT_compl : IsTightIn G r (Set.univ \ {e}) v {r}ᶜ := by
      rw [isTightIn_iff]
      refine ⟨hv, Set.notMem_compl_iff.mpr rfl, fun Ps hP hdisj hcov_Ps ↦ ?_⟩
      refine absurd (isCoverable_iff.mpr ?_) hcov_res
      let lift : Ps → ArrowWalk (restrict G (Set.univ \ {e})).ArrowHom r v :=
        fun p ↦ liftRestrict p.1 (hP p.1 p.2).2
      refine ⟨Set.Subset.rfl, Set.range lift, ?_, ?_, ?_⟩
      · rintro _ ⟨p, rfl⟩
        exact (isPath_liftRestrict _).mpr (hP p.1 p.2).1
      · rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
        rw [disjoint_edgeSet_liftRestrict_iff]
        exact hdisj p₁.2 p₂.2 fun h ↦ hne (congrArg lift (Subtype.ext h))
      · rintro ⟨a, ha_mem⟩ ⟨_, hat⟩
        obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (hcov_Ps ⟨ha_mem, hat⟩)
        refine Set.mem_iUnion₂.mpr ⟨lift ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩, ?_⟩
        have him : Subtype.val '' edgeSet (lift ⟨p, hp⟩) = edgeSet p := by
          rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
        obtain ⟨⟨b, hb⟩, hbm, hba⟩ := him.symm ▸ hap
        dsimp at hba; subst hba; exact hbm
    have hT_eq : T = {r}ᶜ := Set.Subset.antisymm
      (fun x hx hx_eq ↦ root_notMem_maxTightIn G r _ v (hx_eq ▸ hx))
      (subset_maxTightIn hT_compl)
    rw [show maxTightIn G r (Set.univ \ {e}) v = {r}ᶜ from hT_eq]
    exact isFillable_compl_singleton_root G r

end SuperFillable

/-! ### 2. Restriction Invariance and Single-Edge Flame Extension -/

section FlameExtension

universe u v

/-- Deleting `⟨e, Set.mem_insert e F⟩` from `restrict G (insert e F)` recovers `maxTightIn G r F v`
whenever `e ∉ F`. -/
theorem maxTightIn_restrict_insert_sdiff {V : Type u} {E : Type v}
    (G : DirectedMultigraph V E) {r v : V} {F : Set E} {e : E} (heF : e ∉ F) :
    maxTightIn (restrict G (insert e F)) r (Set.univ \ {⟨e, Set.mem_insert e F⟩}) v =
      maxTightIn G r F v := by
  let e₁ : ↥(insert e F) := ⟨e, Set.mem_insert e F⟩
  let G₁ := restrict G (insert e F)
  have htight_iff : ∀ T : Set V,
      IsTightIn G₁ r (Set.univ \ {e₁}) v T ↔ IsTightIn G r F v T := by
    intro T
    rw [isTightIn_iff, isTightIn_iff]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h Ps hP hdisj hcov ↦ ?_,
      fun h Ps hP hdisj hcov ↦ ?_⟩)
    · have hmap : ∀ p : ArrowWalk G.ArrowHom r v,
          ∀ hp : edgeSet p ⊆ F,
          ∃ p₁ : ArrowWalk G₁.ArrowHom r v,
            edgeSet p₁ ⊆ Set.univ \ {e₁} ∧ mapRestrict p₁ = p := by
        intro p hp
        let p₁ : ArrowWalk G₁.ArrowHom r v :=
          liftRestrict p (hp.trans (Set.subset_insert e F))
        refine ⟨p₁, fun ⟨a, ha⟩ ha_mem ↦ ⟨Set.mem_univ _, fun hae₁ ↦ ?_⟩,
          mapRestrict_liftRestrict p _⟩
        have ha_eq : a = e := congrArg Subtype.val (Set.mem_singleton_iff.mp hae₁)
        have him : Subtype.val '' edgeSet p₁ = edgeSet p := by
          dsimp only [p₁]
          rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict]
        exact heF (ha_eq ▸ hp (him ▸ ⟨⟨a, ha⟩, ha_mem, rfl⟩))
      let f_of : Ps → ArrowWalk G₁.ArrowHom r v := fun p ↦ (hmap p.1 (hP p.1 p.2).2).choose
      have hf_spec : ∀ p : Ps, edgeSet (f_of p) ⊆ Set.univ \ {e₁} ∧
          mapRestrict (f_of p) = p.1 := fun p ↦
        (hmap p.1 (hP p.1 p.2).2).choose_spec
      have htrans₁ := h (Set.range f_of)
        (by rintro _ ⟨p, rfl⟩
            exact ⟨isPath_mapRestrict.mp ((hf_spec p).2.symm ▸ (hP p.1 p.2).1), (hf_spec p).1⟩)
        (by rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
            rw [← disjoint_edgeSet_mapRestrict_iff, (hf_spec p₁).2, (hf_spec p₂).2]
            exact hdisj p₁.2 p₂.2 fun heq ↦ hne (congrArg f_of (Subtype.ext heq)))
        (by rintro ⟨a, ha_ins⟩ ⟨⟨_, hae₁⟩, hat⟩
            have haF : a ∈ F := ha_ins.elim
              (fun h ↦ (hae₁ (Set.mem_singleton_iff.mpr (Subtype.ext h))).elim) id
            obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (hcov ⟨haF, hat⟩)
            have him : Subtype.val '' edgeSet (f_of ⟨p, hp⟩) = edgeSet p := by
              rw [← edgeSet_mapRestrict, (hf_spec ⟨p, hp⟩).2]
            obtain ⟨b, hb, hba⟩ := him.symm ▸ hap
            exact Set.mem_iUnion₂.mpr ⟨f_of ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩,
              (Subtype.ext hba : b = ⟨a, ha_ins⟩) ▸ hb⟩)
      rw [isTransversal_iff] at htrans₁ ⊢
      refine ⟨fun a ⟨haF, hsrc, htgt⟩ ↦ ?_, fun p hp ↦ ?_⟩
      · have ha₁ : (⟨a, Set.mem_insert_of_mem _ haF⟩ : ↥(insert e F)) ∈
            inCut G₁ (Set.univ \ {e₁}) T :=
          ⟨⟨Set.mem_univ _, fun heq ↦ by
            have hae : a = e := congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
            exact heF (hae ▸ haF)⟩, hsrc, htgt⟩
        obtain ⟨_, ⟨p, rfl⟩, hap⟩ := Set.mem_iUnion₂.mp (htrans₁.1 ha₁)
        have him : Subtype.val '' edgeSet (f_of p) = edgeSet p.1 := by
          rw [← edgeSet_mapRestrict, (hf_spec p).2]
        exact Set.mem_iUnion₂.mpr ⟨p.1, p.2, him ▸ ⟨_, hap, rfl⟩⟩
      · obtain ⟨a₁, ⟨ha₁_mem, ha₁_cut⟩, huniq⟩ := htrans₁.2 (f_of ⟨p, hp⟩) ⟨⟨p, hp⟩, rfl⟩
        have him : Subtype.val '' edgeSet (f_of ⟨p, hp⟩) = edgeSet p := by
          rw [← edgeSet_mapRestrict, (hf_spec ⟨p, hp⟩).2]
        have ha_p : a₁.1 ∈ edgeSet p := him ▸ ⟨a₁, ha₁_mem, rfl⟩
        refine ⟨a₁.1, ⟨ha_p, (hP p hp).2 ha_p, ha₁_cut.2⟩, fun b ⟨hbp, hbF, hb_cut⟩ ↦ ?_⟩
        obtain ⟨b₁, hb₁, hba⟩ := him.symm ▸ hbp
        have hb₁_cut : b₁ ∈ inCut G₁ (Set.univ \ {e₁}) T := by
          refine ⟨⟨Set.mem_univ _, fun heq ↦ ?_⟩, ?_⟩
          · have hbe : b = e :=
              hba.symm.trans (congrArg Subtype.val (Set.mem_singleton_iff.mp heq))
            exact heF (hbe ▸ hbF)
          · simpa only [G₁, restrict_src, restrict_tgt] using hba ▸ hb_cut
        exact hba.symm.trans (congrArg Subtype.val (huniq b₁ ⟨hb₁, hb₁_cut⟩))
    · let g_of : Ps → ArrowWalk G.ArrowHom r v := fun p ↦ mapRestrict p.1
      have htrans := h (Set.range g_of)
        (by rintro _ ⟨p, rfl⟩
            refine ⟨isPath_mapRestrict.mpr (hP p.1 p.2).1, fun a ha ↦ ?_⟩
            obtain ⟨a₁, ha₁, rfl⟩ := (edgeSet_mapRestrict p.1) ▸ ha
            exact a₁.2.elim
              (fun h ↦ ((hP p.1 p.2).2 ha₁).2 (Subtype.ext h : a₁ = e₁) |>.elim) id)
        (by rintro _ ⟨p₁, rfl⟩ _ ⟨p₂, rfl⟩ hne
            rw [disjoint_edgeSet_mapRestrict_iff]
            exact hdisj p₁.2 p₂.2 fun heq ↦ hne (congrArg g_of (Subtype.ext heq)))
        (by rintro a ⟨haF, hat⟩
            let a₁ : ↥(insert e F) := ⟨a, Set.mem_insert_of_mem _ haF⟩
            have ha₁_sdiff : a₁ ∈ inEdgesAt G₁ (Set.univ \ {e₁}) v :=
              ⟨⟨Set.mem_univ _, fun heq ↦ by
                have hae : a = e := congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
                exact heF (hae ▸ haF)⟩, hat⟩
            obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp (hcov ha₁_sdiff)
            exact Set.mem_iUnion₂.mpr ⟨g_of ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩,
              (edgeSet_mapRestrict p).symm ▸ ⟨a₁, hap, rfl⟩⟩)
      rw [isTransversal_iff] at htrans ⊢
      refine ⟨fun a₁ ⟨⟨_, hae₁⟩, hsrc, htgt⟩ ↦ ?_, fun p hp ↦ ?_⟩
      · have haF : a₁.1 ∈ F :=
          a₁.2.elim (fun heq ↦ (hae₁ (Subtype.ext heq : a₁ = e₁)).elim) id
        obtain ⟨_, ⟨p, rfl⟩, hap⟩ := Set.mem_iUnion₂.mp (htrans.1 ⟨haF, hsrc, htgt⟩)
        rw [edgeSet_mapRestrict] at hap
        obtain ⟨b₁, hb₁, hba⟩ := hap
        exact Set.mem_iUnion₂.mpr ⟨p.1, p.2, (Subtype.ext hba : b₁ = a₁) ▸ hb₁⟩
      · obtain ⟨a, ⟨ha_map, haF, ha_cut⟩, huniq⟩ := htrans.2 (g_of ⟨p, hp⟩) ⟨⟨p, hp⟩, rfl⟩
        rw [edgeSet_mapRestrict] at ha_map
        obtain ⟨a₁, ha₁, rfl⟩ := ha_map
        refine ⟨a₁, ⟨ha₁, ⟨Set.mem_univ _, fun heq ↦ ?_⟩,
          ha_cut⟩, fun b₁ ⟨hb₁, ⟨_, hbe₁⟩, hb_cut⟩ ↦ Subtype.ext ?_⟩
        · have hae : a₁.1 = e := congrArg Subtype.val (Set.mem_singleton_iff.mp heq)
          exact heF (hae ▸ haF)
        · have hbF : b₁.1 ∈ F :=
            b₁.2.elim (fun heq ↦ (hbe₁ (Subtype.ext heq : b₁ = e₁)).elim) id
          exact huniq b₁.1 ⟨(edgeSet_mapRestrict p).symm ▸ ⟨b₁, hb₁, rfl⟩,
            hbF, hb_cut⟩
  ext x
  simp only [maxTightIn_def, maxTight_def, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact exists_congr fun T ↦ and_congr (htight_iff T) Iff.rfl

private lemma isCoverable_restrict_insert_tgt {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V} {F : Set E} {T : Set V} {e : E}
    (hF : IsFlameIn G r F) (heF : e ∉ F) (hrT : r ∉ T) (he : e ∈ inCut G Set.univ T)
    (htr_ne : G.tgt e ≠ r) (hT_fill : IsFillable (restrict G (insert e F)) r T) :
    IsCoverable (restrict G (insert e F)) r (G.tgt e)
      (inEdgesAt (restrict G (insert e F)) Set.univ (G.tgt e)) := by
  classical
  let G₁ := restrict G (insert e F)
  let e₁ : ↥(insert e F) := ⟨e, Set.mem_insert e F⟩
  obtain ⟨-, P_fill, hP_sp, hP_disj, hP_mem⟩ := isFillable_iff.mp hT_fill
  obtain ⟨-, Qs, hQ, hQdisj, hQcov⟩ :=
    isCoverable_iff.mp (hF.isCoverable_inEdgesAt (G.tgt e) htr_ne)
  let lift_q : Qs → ArrowWalk G₁.ArrowHom r (G.tgt e) := fun q ↦
    liftRestrict (mapRestrict q.1)
      ((edgeSet_mapRestrict_subset q.1).trans (Set.subset_insert e F))
  have hqlift_path : ∀ q : Qs, (lift_q q).IsPath := fun q ↦
    (isPath_liftRestrict _).mpr (isPath_mapRestrict.mpr (hQ q.1 q.2))
  have hqlift_edge : ∀ q : Qs, Subtype.val '' edgeSet (lift_q q) =
      Subtype.val '' edgeSet q.1 := fun q ↦ by
    dsimp only [lift_q]
    rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict, edgeSet_mapRestrict]
  have hqlift_disj : Pairwise fun q₁ q₂ : Qs ↦
      Disjoint (edgeSet (lift_q q₁)) (edgeSet (lift_q q₂)) := fun q₁ q₂ hne ↦ by
    dsimp only [lift_q]
    rw [disjoint_edgeSet_liftRestrict_iff, disjoint_edgeSet_mapRestrict_iff]
    exact hQdisj q₁.2 q₂.2 fun h ↦ hne (Subtype.ext h)
  have he₁_not_lift : ∀ q : Qs, e₁ ∉ edgeSet (lift_q q) := fun q hmem ↦ by
    have hm : e ∈ Subtype.val '' edgeSet (lift_q q) := ⟨e₁, hmem, rfl⟩
    rw [hqlift_edge] at hm
    obtain ⟨⟨a, haF⟩, -, hae⟩ := hm
    exact heF (hae ▸ haF)
  have hex_f : ∀ q : Qs, ∃ (f : ↥(insert e F)) (hf : f ∈ edgeSet (lift_q q)),
      f ∈ inCut G₁ Set.univ T ∧
        ∀ x ∈ (terminalSegment (lift_q q) f hf).vertices, x ≠ G₁.src f → x ∈ T := fun q ↦ by
    obtain ⟨f, hf, hfcut, hstay, -⟩ := exists_last_inCut_edge (lift_q q) hrT he.2.2
    exact ⟨f, hf, hfcut, hstay⟩
  let f_of : Qs → ↥(insert e F) := fun q ↦ (hex_f q).choose
  have hf_mem : ∀ q : Qs, f_of q ∈ edgeSet (lift_q q) := fun q ↦ (hex_f q).choose_spec.choose
  have hf_cut : ∀ q : Qs, f_of q ∈ inCut G₁ Set.univ T :=
    fun q ↦ (hex_f q).choose_spec.choose_spec.1
  have hstay_q : ∀ q : Qs, ∀ x ∈ (terminalSegment (lift_q q) (f_of q) (hf_mem q)).vertices,
      x ≠ G₁.src (f_of q) → x ∈ T := fun q ↦ (hex_f q).choose_spec.choose_spec.2
  let tail_q : ∀ q : Qs, ArrowWalk G₁.ArrowHom (G₁.tgt (f_of q)) (G.tgt e) := fun q ↦
    (exists_comp_eq_terminalSegment (lift_q q) (f_of q) (hf_mem q)).choose
  have htail_eq : ∀ q : Qs, terminalSegment (lift_q q) (f_of q) (hf_mem q) =
      ((nil (G₁.src (f_of q))).cons ⟨f_of q, rfl, rfl⟩).comp (tail_q q) :=
    fun q ↦ (exists_comp_eq_terminalSegment _ _ _).choose_spec
  have htail_path : ∀ q : Qs, (tail_q q).IsPath := fun q ↦ by
    have hp := isPath_terminalSegment (hqlift_path q) (f_of q) (hf_mem q)
    rw [htail_eq] at hp; exact hp.of_comp_right
  have htail_sub : ∀ q : Qs, edgeSet (tail_q q) ⊆ edgeSet (lift_q q) := fun q a ha ↦
    terminalSegment_edgeSet_subset _ _ _ (by
      rw [htail_eq, edgeSet_comp]; exact Or.inr ha)
  have htail_inT : ∀ q : Qs, ∀ x ∈ (tail_q q).vertices, x ∈ T := fun q x hx ↦ by
    have htp := isPath_terminalSegment (hqlift_path q) (f_of q) (hf_mem q)
    rw [htail_eq, isPath_def, vertices_nil_cons_comp] at htp
    have hx_ne : x ≠ G₁.src (f_of q) := fun h ↦ (List.nodup_cons.mp htp).1 (h ▸ hx)
    exact hstay_q q x (by
      rw [htail_eq, vertices_nil_cons_comp]; exact List.mem_cons_of_mem _ hx)
      hx_ne
  let P_of : ∀ q : Qs, ArrowWalk G₁.ArrowHom r (G₁.tgt (f_of q)) :=
    fun q ↦ P_fill ⟨f_of q, hf_cut q⟩
  have hP_of_stay : ∀ q : Qs, ∀ x ∈ (P_of q).vertices, x ∈ T → x = G₁.tgt (f_of q) :=
    fun q x hx hxT ↦ by_contra fun hne ↦
      ((isSetPath_root_iff hrT (hf_cut q).2.2 (P_of q)).mp
        (hP_sp ⟨f_of q, hf_cut q⟩)).2 x hx hne hxT
  let R : Qs → ArrowWalk G₁.ArrowHom r (G.tgt e) := fun q ↦ (P_of q).comp (tail_q q)
  let he_cut₁ : e₁ ∈ inCut G₁ Set.univ T := ⟨Set.mem_univ _, he.2⟩
  let R_e : ArrowWalk G₁.ArrowHom r (G.tgt e) := P_fill ⟨e₁, he_cut₁⟩
  have hRe_stay : ∀ x ∈ R_e.vertices, x ∈ T → x = G.tgt e := fun x hx hxT ↦
    by_contra fun hne ↦
      ((isSetPath_root_iff hrT he_cut₁.2.2 R_e).mp (hP_sp ⟨e₁, he_cut₁⟩)).2 x hx hne hxT
  have hR_disj : Pairwise fun q₁ q₂ : Qs ↦ Disjoint (edgeSet (R q₁)) (edgeSet (R q₂)) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    have hf_ne : f_of q₁ ≠ f_of q₂ := fun heq ↦
      Set.disjoint_left.mp (hqlift_disj hne) (hf_mem q₁) (heq ▸ hf_mem q₂)
    have hP_disj' : Disjoint (edgeSet (P_of q₁)) (edgeSet (P_of q₂)) :=
      hP_disj (fun h ↦ hf_ne (congrArg Subtype.val h))
    have htail_disj : Disjoint (edgeSet (tail_q q₁)) (edgeSet (tail_q q₂)) :=
      (hqlift_disj hne).mono (htail_sub q₁) (htail_sub q₂)
    have hcross : ∀ {a₁ a₂ : Qs}, a₁ ≠ a₂ →
        a ∈ edgeSet (P_of a₁) → a ∈ edgeSet (tail_q a₂) → False :=
      fun {a₁ a₂} hab haP haT ↦ by
        have ht_inT : G₁.tgt a ∈ T :=
          htail_inT a₂ _ (tgt_mem_vertices_of_mem_edgeSet haT)
        have ht_eq : G₁.tgt a = G₁.tgt (f_of a₁) := hP_of_stay a₁ _
          (tgt_mem_vertices_of_mem_edgeSet haP) ht_inT
        have hrt : r ≠ G₁.tgt (f_of a₁) := fun h ↦ hrT (h ▸ (hf_cut a₁).2.2)
        have hP_path := (isSetPath_iff.mp (hP_sp ⟨f_of a₁, hf_cut a₁⟩)).2.2.1
        have hlast := lastEdge_eq_of_tgt_eq hP_path (hP_mem ⟨f_of a₁, hf_cut a₁⟩) hrt
        have ha_eq : a = f_of a₁ :=
          ((isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge hrt hP_path haP).mp ht_eq).trans hlast
        exact Set.disjoint_left.mp (hqlift_disj hab) (hf_mem a₁) (ha_eq ▸ htail_sub a₂ haT)
    rw [edgeSet_comp] at ha₁ ha₂
    rcases ha₁ with ha₁' | ha₁' <;> rcases ha₂ with ha₂' | ha₂'
    · exact Set.disjoint_left.mp hP_disj' ha₁' ha₂'
    · exact hcross hne ha₁' ha₂'
    · exact hcross hne.symm ha₂' ha₁'
    · exact Set.disjoint_left.mp htail_disj ha₁' ha₂'
  have hRe_disj : ∀ q : Qs, Disjoint (edgeSet R_e) (edgeSet (R q)) := fun q ↦ by
    rw [Set.disjoint_left]
    intro a ha_e ha_q
    have hf_ne : e₁ ≠ f_of q := fun heq ↦ he₁_not_lift q (heq ▸ hf_mem q)
    have hP_disj' : Disjoint (edgeSet R_e) (edgeSet (P_of q)) :=
      hP_disj (fun h ↦ hf_ne (congrArg Subtype.val h))
    rw [edgeSet_comp] at ha_q
    rcases ha_q with ha_P | ha_tail
    · exact Set.disjoint_left.mp hP_disj' ha_e ha_P
    · have ht_inT : G₁.tgt a ∈ T :=
        htail_inT q _ (tgt_mem_vertices_of_mem_edgeSet ha_tail)
      have ht_eq : G₁.tgt a = G.tgt e := hRe_stay _
        (tgt_mem_vertices_of_mem_edgeSet ha_e) ht_inT
      have hP_path := (isSetPath_iff.mp (hP_sp ⟨e₁, he_cut₁⟩)).2.2.1
      have hlast := lastEdge_eq_of_tgt_eq hP_path (hP_mem ⟨e₁, he_cut₁⟩) htr_ne.symm
      have ha_eq : a = e₁ :=
        ((isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge htr_ne.symm hP_path ha_e).mp ht_eq).trans hlast
      exact he₁_not_lift q (ha_eq ▸ htail_sub q ha_tail)
  rw [isCoverable_iff]
  refine ⟨Set.Subset.rfl, insert R_e (Set.range R), ?_, ?_, ?_⟩
  · rintro p (rfl | ⟨q, rfl⟩)
    · exact (isSetPath_iff.mp (hP_sp ⟨e₁, he_cut₁⟩)).2.2.1
    · exact IsPath.comp_of_inter_eq
        (isSetPath_iff.mp (hP_sp ⟨f_of q, hf_cut q⟩)).2.2.1 (htail_path q)
        fun x hxP hxT ↦ hP_of_stay q x hxP (htail_inT q x hxT)
  · rintro p₁ (rfl | ⟨q₁, rfl⟩) p₂ (rfl | ⟨q₂, rfl⟩) hne
    · exact (hne rfl).elim
    · exact hRe_disj q₂
    · exact (hRe_disj q₁).symm
    · exact hR_disj fun h ↦ hne (congrArg R h)
  · rintro ⟨a, ha_ins⟩ ⟨_, hat⟩
    by_cases hae : a = e
    · have ha₁ : (⟨a, ha_ins⟩ : ↥(insert e F)) = e₁ := Subtype.ext hae
      exact Set.mem_iUnion₂.mpr ⟨R_e, Set.mem_insert _ _, ha₁ ▸ hP_mem ⟨e₁, he_cut₁⟩⟩
    · have haF : a ∈ F := ha_ins.elim (fun h ↦ (hae h).elim) id
      obtain ⟨q, hq, haq⟩ := Set.mem_iUnion₂.mp
        (hQcov (⟨Set.mem_univ _, hat⟩ : ⟨a, haF⟩ ∈ inEdgesAt (restrict G F) Set.univ (G.tgt e)))
      have ha_lift : (⟨a, ha_ins⟩ : ↥(insert e F)) ∈ edgeSet (lift_q ⟨q, hq⟩) := by
        have him : a ∈ Subtype.val '' edgeSet (lift_q ⟨q, hq⟩) := by
          rw [hqlift_edge]; exact ⟨⟨a, haF⟩, haq, rfl⟩
        obtain ⟨b, hb, hba⟩ := him
        exact (Subtype.ext hba : b = ⟨a, ha_ins⟩) ▸ hb
      have ha_last : (⟨a, ha_ins⟩ : ↥(insert e F)) = lastEdge (lift_q ⟨q, hq⟩) htr_ne.symm :=
        (isPath_mem_edgeSet_tgt_eq_iff_eq_lastEdge htr_ne.symm
          (hqlift_path ⟨q, hq⟩) ha_lift).mp hat
      have ha_term : (⟨a, ha_ins⟩ : ↥(insert e F)) ∈
          edgeSet (terminalSegment (lift_q ⟨q, hq⟩) (f_of ⟨q, hq⟩) (hf_mem ⟨q, hq⟩)) :=
        ha_last ▸ lastEdge_mem_terminalSegment htr_ne.symm _ _ _
      rw [htail_eq, edgeSet_comp, edgeSet_cons, edgeSet_nil, Set.mem_union, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at ha_term
      refine Set.mem_iUnion₂.mpr ⟨R ⟨q, hq⟩, Set.mem_insert_of_mem _ ⟨⟨q, hq⟩, rfl⟩, ?_⟩
      rw [edgeSet_comp]
      rcases ha_term with h_eq | ha_tail
      · exact Or.inl (h_eq ▸ hP_mem ⟨f_of ⟨q, hq⟩, hf_cut ⟨q, hq⟩⟩)
      · exact Or.inr ha_tail

private lemma isCoverable_restrict_insert_of_ne_tgt {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r w : V} {F : Set E} {e : E}
    (hF : IsFlameIn G r F) (hw : w ≠ r) (hwe : w ≠ G.tgt e) :
    IsCoverable (restrict G (insert e F)) r w
      (inEdgesAt (restrict G (insert e F)) Set.univ w) := by
  obtain ⟨-, Qs, hQ, hQdisj, hQcov⟩ := isCoverable_iff.mp (hF.isCoverable_inEdgesAt w hw)
  let G₁ := restrict G (insert e F)
  let lift_q : Qs → ArrowWalk G₁.ArrowHom r w := fun q ↦
    liftRestrict (mapRestrict q.1)
      ((edgeSet_mapRestrict_subset q.1).trans (Set.subset_insert e F))
  rw [isCoverable_iff]
  refine ⟨Set.Subset.rfl, Set.range lift_q, ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (isPath_liftRestrict _).mpr (isPath_mapRestrict.mpr (hQ q.1 q.2))
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
    dsimp only [lift_q]
    rw [disjoint_edgeSet_liftRestrict_iff, disjoint_edgeSet_mapRestrict_iff]
    exact hQdisj q₁.2 q₂.2 fun h ↦ hne (congrArg lift_q (Subtype.ext h))
  · rintro ⟨a, ha_ins⟩ ⟨_, hat⟩
    have hae : a ≠ e := fun h ↦ hwe (hat.symm.trans (congrArg G.tgt h))
    have haF : a ∈ F := ha_ins.elim (fun h ↦ (hae h).elim) id
    obtain ⟨q, hq, haq⟩ := Set.mem_iUnion₂.mp
      (hQcov (⟨Set.mem_univ _, hat⟩ : ⟨a, haF⟩ ∈ inEdgesAt (restrict G F) Set.univ w))
    have him : a ∈ Subtype.val '' edgeSet (lift_q ⟨q, hq⟩) := by
      dsimp only [lift_q]
      rw [← edgeSet_mapRestrict, mapRestrict_liftRestrict, edgeSet_mapRestrict]
      exact ⟨⟨a, haF⟩, haq, rfl⟩
    obtain ⟨b, hb, hba⟩ := him
    exact Set.mem_iUnion₂.mpr ⟨lift_q ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩,
      (Subtype.ext hba : b = ⟨a, ha_ins⟩) ▸ hb⟩

/-- If `F` is a flame in `G` rooted at `r`, `v ≠ r`, and `e ∉ F` belongs to
`inCut G Set.univ (maxTightIn G r F v)`, then `insert e F` is also a flame in `G` rooted at `r`. -/
theorem IsFlameIn.insert_of_mem_inCut_maxTightIn {V : Type u} {E : Type v}
    {G : DirectedMultigraph V E} {r : V} {F : Set E} (hF : IsFlameIn G r F)
    {v : V} (hv : v ≠ r) {e : E} (heF : e ∉ F)
    (he : e ∈ inCut G Set.univ (maxTightIn G r F v)) :
    IsFlameIn G r (insert e F) := by
  let T := maxTightIn G r F v
  have hrT : r ∉ T := root_notMem_maxTightIn G r F v
  have hst_ne : G.src e ≠ G.tgt e := fun h ↦ he.2.1 (h ▸ he.2.2)
  have htr_ne : G.tgt e ≠ r := fun h ↦ hrT (h ▸ he.2.2)
  let G₁ := restrict G (insert e F)
  let e₁ : ↥(insert e F) := ⟨e, Set.mem_insert e F⟩
  have hloop₁ : G₁.IsLoopless := by
    rw [isLoopless_def]
    rintro ⟨a, ha⟩
    exact ha.elim (fun h ↦ h ▸ hst_ne) fun haF ↦ hF.isLoopless ⟨a, haF⟩
  have hroot₁ : G₁.IsRooted r := by
    rw [isRooted_iff]
    rintro ⟨a, ha⟩
    exact ha.elim (fun h ↦ h ▸ htr_ne) fun haF ↦ hF.isRooted ⟨a, haF⟩
  have hT_eq : maxTightIn G₁ r (Set.univ \ {e₁}) v = T :=
    maxTightIn_restrict_insert_sdiff G heF
  have he₁_cut : e₁ ∈ inCut G₁ Set.univ (maxTightIn G₁ r (Set.univ \ {e₁}) v) := by
    rw [hT_eq]; exact ⟨Set.mem_univ _, he.2⟩
  have hT_fill : IsFillable G₁ r T := by
    rw [← hT_eq]
    exact isFillable_maxTightIn_sdiff_singleton G₁ hroot₁ hv he₁_cut
  rw [isFlameIn_def, isFlame_iff]
  refine ⟨hloop₁, hroot₁, fun w hw ↦ ?_⟩
  by_cases hwe : w = G.tgt e
  · subst hwe
    exact isCoverable_restrict_insert_tgt hF heF hrT he htr_ne hT_fill
  · exact isCoverable_restrict_insert_of_ne_tgt hF hw hwe

end FlameExtension

end Papers.arxiv_2602_01184
