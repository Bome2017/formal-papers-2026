module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.ReconstructionSmall

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Component-Occupancy Decomposition of Two-Token Graphs

Formalization under standard Lean axioms of the connected-component occupancy decomposition and
Step 1 of the proof of the main reconstruction theorem in Section 6 of
Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Occupancy sectors**: `TokenSector`, `tokenOccupancy`, `tokenOccupancy_eq_inl_iff`,
  `tokenOccupancy_eq_inr_iff`, `tokenOccupancy_eq_inr_tokenPair_iff`, `sectorSet`, `sectorSet_def`,
  `mem_sectorSet_iff`, `mem_sectorSet_inl_iff`, `mem_sectorSet_inr_tokenPair_iff`.
- **Sector isomorphisms**: `internalSectorIso`, `internalSectorIsoTopFinOne`, `mixedSectorIso`,
  `mixedSectorIsoRightOfCardOne`, `mixedSectorIsoLeftOfCardOne`.
- **Component decomposition**: `tokenComponentEquivSector`, `tokenComponentEquivSector_apply_mk`,
  `supp_eq_sectorSet`, `component_iso_top_fin_one_of_eq_inl`,
  `component_iso_and_isCartesianPrime_of_eq_inl`, `component_iso_boxProd_of_eq_inr`,
  `component_iso_right_of_eq_inr_card_one`, `component_iso_left_of_eq_inr_card_one`,
  `not_isCartesianPrime_of_eq_inr`, `connectedComponent_twoTokenGraph_dichotomy`.
- **Counting and Step 1 uniqueness**: `natCard_connectedComponent_twoTokenGraph`,
  `natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso`.

## Source correspondence

`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`, Section 6,
Proof of Theorem `\label{thm:all}`, Step 1 (lines 876–904):
- Component-occupancy decomposition and sector isomorphisms: `tokenComponentEquivSector`,
  `internalSectorIso`, `internalSectorIsoTopFinOne`, `mixedSectorIso`,
  `connectedComponent_twoTokenGraph_dichotomy`.
- Exact component count formula: `natCard_connectedComponent_twoTokenGraph`.
- Recovery of component and isolate counts:
  `natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Occupancy Types and Sectors -/

section Occupancy

/-- Occupancy sectors of two-token configurations in `K`: either an internal sector indexed by a
non-isolated connected component `C` (`2 ≤ Nat.card C.supp`), or a mixed sector indexed by an
unordered pair of distinct connected components. -/
abbrev TokenSector {V : Type*} (K : SimpleGraph V) :=
  {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} ⊕
    {S : Finset K.ConnectedComponent // S.card = 2}

private lemma two_le_natCard_supp_of_pair {V : Type*} [Finite V] {K : SimpleGraph V}
    {C : K.ConnectedComponent} {P : {s : Finset V // s.card = 2}}
    (hP : ∀ v ∈ P.1, v ∈ C.supp) : 2 ≤ Nat.card C.supp := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype C.supp := Fintype.ofFinite C.supp
  have hsub : (P.1.subtype (· ∈ C.supp)).card = 2 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hP, P.2]
  rw [Nat.card_eq_fintype_card, ← hsub]
  exact Finset.card_le_univ _

/-- Assign each `2`-token configuration `P` of `K` to its component-occupancy sector. -/
noncomputable def tokenOccupancy {V : Type*} [Finite V] (K : SimpleGraph V)
    (P : {s : Finset V // s.card = 2}) : TokenSector K := by
  classical
  let im := P.1.image K.connectedComponentMk
  have hpos : 1 ≤ im.card := by
    rw [Nat.succ_le_iff, Finset.card_pos, Finset.image_nonempty]
    exact Finset.card_pos.mp (by omega : 0 < P.1.card)
  have hle : im.card ≤ 2 := Finset.card_image_le.trans_eq P.2
  exact if h1 : im.card = 1 then
    let C := (Finset.card_eq_one.mp h1).choose
    have hC : ∀ v ∈ P.1, v ∈ C.supp := fun v hv ↦ by
      have hmem : K.connectedComponentMk v ∈ ({C} : Finset K.ConnectedComponent) :=
        (Finset.card_eq_one.mp h1).choose_spec ▸ Finset.mem_image_of_mem _ hv
      exact (ConnectedComponent.mem_supp_iff C v).mpr (Finset.mem_singleton.mp hmem)
    Sum.inl ⟨C, two_le_natCard_supp_of_pair hC⟩
  else
    Sum.inr ⟨im, by omega⟩

@[simp]
theorem tokenOccupancy_eq_inl_iff {V : Type*} [Finite V] (K : SimpleGraph V)
    (P : {s : Finset V // s.card = 2}) (C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}) :
    tokenOccupancy K P = Sum.inl C ↔ ∀ v ∈ P.1, v ∈ C.1.supp := by
  classical
  dsimp only [tokenOccupancy]
  set im := P.1.image K.connectedComponentMk
  split_ifs with h1
  · constructor
    · intro heq v hv
      have hC_eq : (Finset.card_eq_one.mp h1).choose = C.1 :=
        congrArg Subtype.val (Sum.inl.inj heq)
      have hmem : K.connectedComponentMk v ∈ ({C.1} : Finset K.ConnectedComponent) := by
        rw [← hC_eq, ← (Finset.card_eq_one.mp h1).choose_spec]
        exact Finset.mem_image_of_mem _ hv
      exact (ConnectedComponent.mem_supp_iff C.1 v).mpr (Finset.mem_singleton.mp hmem)
    · intro hC
      have him : im = {C.1} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < P.1.card)
          rw [(ConnectedComponent.mem_supp_iff C.1 v).mp (hC v hv) |>.symm]
          exact Finset.mem_image_of_mem _ hv,
         fun D hD ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hD
          exact (ConnectedComponent.mem_supp_iff C.1 v).mp (hC v hv)⟩
      have hch : (Finset.card_eq_one.mp h1).choose = C.1 :=
        Finset.singleton_injective ((Finset.card_eq_one.mp h1).choose_spec.symm.trans him)
      exact congrArg Sum.inl (Subtype.ext hch)
  · constructor
    · intro heq; cases heq
    · intro hC
      exfalso
      have him : im.card = 1 := by
        have hsub : im ⊆ {C.1} := fun D hD ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hD
          exact Finset.mem_singleton.mpr ((ConnectedComponent.mem_supp_iff C.1 v).mp (hC v hv))
        have hne : im.Nonempty := (Finset.card_pos.mp (by omega : 0 < P.1.card)).image _
        exact le_antisymm ((Finset.card_le_card hsub).trans_eq (Finset.card_singleton C.1))
          (Finset.card_pos.mpr hne)
      exact h1 him

theorem tokenOccupancy_eq_inr_iff {V : Type*} [Finite V] (K : SimpleGraph V)
    (P : {s : Finset V // s.card = 2}) (S : {S : Finset K.ConnectedComponent // S.card = 2}) :
    tokenOccupancy K P = Sum.inr S ↔
      ∀ C : K.ConnectedComponent, C ∈ S.1 ↔ ∃ v ∈ P.1, v ∈ C.supp := by
  classical
  dsimp only [tokenOccupancy]
  set im := P.1.image K.connectedComponentMk
  have him_mem : ∀ C : K.ConnectedComponent, C ∈ im ↔ ∃ v ∈ P.1, v ∈ C.supp := fun C ↦ by
    simp only [im, Finset.mem_image, ConnectedComponent.mem_supp_iff]
  split_ifs with h1
  · constructor
    · intro heq; cases heq
    · intro hS
      exfalso
      have hcard : im.card = 2 := by
        rw [show im = S.1 from Finset.ext fun C ↦ (him_mem C).trans (hS C).symm, S.2]
      exact absurd (h1.symm.trans hcard) (by decide)
  · constructor
    · intro heq C
      have hSeq : im = S.1 := congrArg Subtype.val (Sum.inr.inj heq)
      rw [← hSeq]; exact him_mem C
    · intro hS
      exact congrArg Sum.inr (Subtype.ext (Finset.ext fun C ↦ (him_mem C).trans (hS C).symm))

@[simp]
theorem tokenOccupancy_eq_inr_tokenPair_iff {V : Type*} [Finite V] (K : SimpleGraph V)
    (P : {s : Finset V // s.card = 2}) {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂) :
    tokenOccupancy K P = Sum.inr (tokenPair hC) ↔
      ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ huv : u ≠ v, P = tokenPair huv := by
  classical
  rw [tokenOccupancy_eq_inr_iff]
  constructor
  · intro hS
    obtain ⟨u, huP, huC⟩ := (hS C₁).mp ((mem_tokenPair_iff hC).mpr (Or.inl rfl))
    obtain ⟨v, hvP, hvC⟩ := (hS C₂).mp ((mem_tokenPair_iff hC).mpr (Or.inr rfl))
    have huv : u ≠ v := fun h ↦ hC (by
      rw [← (ConnectedComponent.mem_supp_iff C₁ u).mp huC, h,
        (ConnectedComponent.mem_supp_iff C₂ v).mp hvC])
    have hPeq : P = tokenPair huv := Subtype.ext <| (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        simp only [val_tokenPair huv, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl; exacts [huP, hvP])
      (by rw [val_tokenPair huv, Finset.card_pair huv, P.2])).symm
    exact ⟨u, huC, v, hvC, huv, hPeq⟩
  · rintro ⟨u, huC, v, hvC, huv, rfl⟩ C
    rw [mem_tokenPair_iff hC]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨u, (mem_tokenPair_iff huv).mpr (Or.inl rfl), huC⟩
      · exact ⟨v, (mem_tokenPair_iff huv).mpr (Or.inr rfl), hvC⟩
    · rintro ⟨w, hwP, hwC⟩
      rw [mem_tokenPair_iff] at hwP
      rcases hwP with rfl | rfl
      · exact Or.inl (((ConnectedComponent.mem_supp_iff C w).mp hwC).symm.trans
          ((ConnectedComponent.mem_supp_iff C₁ w).mp huC))
      · exact Or.inr (((ConnectedComponent.mem_supp_iff C w).mp hwC).symm.trans
          ((ConnectedComponent.mem_supp_iff C₂ w).mp hvC))

/-- The set of two-token configurations belonging to sector `s : TokenSector K`. -/
def sectorSet {V : Type*} [Finite V] (K : SimpleGraph V) (s : TokenSector K) :
    Set {s : Finset V // s.card = 2} :=
  {P | tokenOccupancy K P = s}

/-- Definitional unfolding of `sectorSet`. -/
theorem sectorSet_def {V : Type*} [Finite V] (K : SimpleGraph V) (s : TokenSector K) :
    sectorSet K s = {P | tokenOccupancy K P = s} := by
  rfl

@[simp, grind =]
theorem mem_sectorSet_iff {V : Type*} [Finite V] (K : SimpleGraph V) (s : TokenSector K)
    (P : {s : Finset V // s.card = 2}) :
    P ∈ sectorSet K s ↔ tokenOccupancy K P = s :=
  Iff.rfl

theorem mem_sectorSet_inl_iff {V : Type*} [Finite V] (K : SimpleGraph V)
    (C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}) (P : {s : Finset V // s.card = 2}) :
    P ∈ sectorSet K (Sum.inl C) ↔ ∀ v ∈ P.1, v ∈ C.1.supp := by
  rw [mem_sectorSet_iff, tokenOccupancy_eq_inl_iff]

theorem mem_sectorSet_inr_tokenPair_iff {V : Type*} [Finite V] (K : SimpleGraph V)
    {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂) (P : {s : Finset V // s.card = 2}) :
    P ∈ sectorSet K (Sum.inr (tokenPair hC)) ↔
      ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ huv : u ≠ v, P = tokenPair huv := by
  rw [mem_sectorSet_iff, tokenOccupancy_eq_inr_tokenPair_iff]

end Occupancy

/-! ### 2. Sector Subgraph Isomorphisms -/

section SectorIsos

private lemma ne_of_mem_supp {V : Type*} {K : SimpleGraph V} {C₁ C₂ : K.ConnectedComponent}
    (hC : C₁ ≠ C₂) {u v : V} (hu : u ∈ C₁.supp) (hv : v ∈ C₂.supp) : u ≠ v := fun h ↦ hC <| by
  rw [← (ConnectedComponent.mem_supp_iff C₁ u).mp hu, h,
    (ConnectedComponent.mem_supp_iff C₂ v).mp hv]

/-- An internal sector indexed by `C` is isomorphic to `(K.induce C.1.supp).twoTokenGraph`. -/
noncomputable def internalSectorIso {V : Type*} [Finite V] (K : SimpleGraph V)
    (C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}) :
    K.twoTokenGraph.induce (sectorSet K (Sum.inl C)) ≃g (K.induce C.1.supp).twoTokenGraph :=
  let _ := Classical.decPred (· ∈ C.1.supp)
  { toFun := fun P ↦ ⟨P.1.1.subtype (· ∈ C.1.supp), by
      rw [Finset.card_subtype, Finset.filter_true_of_mem ((mem_sectorSet_inl_iff K C P.1).mp P.2),
        P.1.2]⟩
    invFun := fun Q ↦ ⟨⟨Q.1.map (Function.Embedding.subtype _), by simp [Q.2]⟩,
      (mem_sectorSet_inl_iff K C _).mpr fun v hv ↦ by
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv; exact w.2⟩
    left_inv := fun P ↦ Subtype.ext <| Subtype.ext <| Finset.ext fun v ↦ by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨(mem_sectorSet_inl_iff K C P.1).mp P.2 v hv, hv⟩⟩
    right_inv := fun Q ↦ Subtype.ext <| Finset.ext fun v ↦ by
      simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right, Subtype.coe_eta]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.2, h⟩⟩
    map_rel_iff' := fun {P₁ P₂} ↦ by
      change (K.induce C.1.supp).twoTokenGraph.Adj _ _ ↔ K.twoTokenGraph.Adj P₁.1 P₂.1
      rw [tokenGraph_adj_iff_exists_sdiff, tokenGraph_adj_iff_exists_sdiff]
      constructor
      · rintro ⟨u, v, huv, hPQ, hQP⟩
        change ((P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
            (P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) = {u} at hPQ
        change ((P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
            (P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) = {v} at hQP
        refine ⟨u.1, v.1, huv, Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩
        · constructor
          · rintro ⟨hz1, hz2⟩
            have hzC : z ∈ C.1.supp := (mem_sectorSet_inl_iff K C P₁.1).mp P₁.2 z hz1
            have hmem : (⟨z, hzC⟩ : C.1.supp) ∈
                ((P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
                  (P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) :=
              ⟨by simpa using hz1, by simpa using hz2⟩
            rw [hPQ] at hmem; exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
          · intro hz; rw [Set.mem_singleton_iff.mp hz]
            have hu : u ∈ ((P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
                (P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) := hPQ ▸ Set.mem_singleton u
            exact ⟨by simpa using hu.1, by simpa using hu.2⟩
        · constructor
          · rintro ⟨hz1, hz2⟩
            have hzC : z ∈ C.1.supp := (mem_sectorSet_inl_iff K C P₂.1).mp P₂.2 z hz1
            have hmem : (⟨z, hzC⟩ : C.1.supp) ∈
                ((P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
                  (P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) :=
              ⟨by simpa using hz1, by simpa using hz2⟩
            rw [hQP] at hmem; exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)
          · intro hz; rw [Set.mem_singleton_iff.mp hz]
            have hv : v ∈ ((P₂.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) : Set C.1.supp) \
                (P₁.1.1.subtype (· ∈ C.1.supp) : Finset C.1.supp) := hQP ▸ Set.mem_singleton v
            exact ⟨by simpa using hv.1, by simpa using hv.2⟩
      · rintro ⟨u, v, huv, hPQ, hQP⟩
        have hu1 : u ∈ P₁.1.1 := ((Set.ext_iff.mp hPQ u).mpr rfl).1
        have hv2 : v ∈ P₂.1.1 := ((Set.ext_iff.mp hQP v).mpr rfl).1
        have huC : u ∈ C.1.supp := (mem_sectorSet_inl_iff K C P₁.1).mp P₁.2 u hu1
        have hvC : v ∈ C.1.supp := (mem_sectorSet_inl_iff K C P₂.1).mp P₂.2 v hv2
        refine ⟨⟨u, huC⟩, ⟨v, hvC⟩, huv, Set.ext fun z ↦ ?_, Set.ext fun z ↦ ?_⟩
        · have hz := Set.ext_iff.mp hPQ z.1
          simpa [Subtype.ext_iff] using hz
        · have hz := Set.ext_iff.mp hQP z.1
          simpa [Subtype.ext_iff] using hz }

private noncomputable def isoTopFinOneOfNatCardEqOne {α : Type*} (G : SimpleGraph α)
    (h1 : Nat.card α = 1) : G ≃g (⊤ : SimpleGraph (Fin 1)) :=
  let _ : Subsingleton α := (Nat.card_eq_one_iff_unique.mp h1).1
  let _ : Nonempty α := (Nat.card_eq_one_iff_unique.mp h1).2
  { toFun := fun _ ↦ 0
    invFun := fun _ ↦ Classical.arbitrary α
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_rel_iff' := fun {a b} ↦ by
      rw [Subsingleton.elim a b]
      simp }

/-- When `Nat.card C.1.supp = 2`, the internal sector of `C` is isomorphic to `K₁`. -/
noncomputable def internalSectorIsoTopFinOne {V : Type*} [Finite V] (K : SimpleGraph V)
    {C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}} (h2 : Nat.card C.1.supp = 2) :
    K.twoTokenGraph.induce (sectorSet K (Sum.inl C)) ≃g (⊤ : SimpleGraph (Fin 1)) := by
  refine (internalSectorIso K C).trans (isoTopFinOneOfNatCardEqOne _ ?_)
  rw [natCard_tokenTwo_eq_choose_two, h2]; decide

/-- A mixed sector indexed by distinct components `C₁ ≠ C₂` is isomorphic to the Cartesian box
product `(K.induce C₁.supp) □ (K.induce C₂.supp)`. -/
noncomputable def mixedSectorIso {V : Type*} [Finite V] (K : SimpleGraph V)
    {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂) :
    K.twoTokenGraph.induce (sectorSet K (Sum.inr (tokenPair hC))) ≃g
      (K.induce C₁.supp) □ (K.induce C₂.supp) := by
  let f : C₁.supp × C₂.supp → sectorSet K (Sum.inr (tokenPair hC)) := fun p ↦
    ⟨tokenPair (ne_of_mem_supp hC p.1.2 p.2.2),
      (mem_sectorSet_inr_tokenPair_iff K hC _).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, _, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
    · have hval := congrArg Subtype.val heq
      dsimp only [f] at hval
      rw [tokenPair_eq_iff] at hval
      rcases hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · exact (ne_of_mem_supp hC a₁.2 b₂.2 h1).elim
    · obtain ⟨u, hu, v, hv, huv, hPeq⟩ := (mem_sectorSet_inr_tokenPair_iff K hC P).mp hP
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext hPeq.symm⟩
  let iso : (K.induce C₁.supp) □ (K.induce C₂.supp) ≃g
      K.twoTokenGraph.induce (sectorSet K (Sum.inr (tokenPair hC))) :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {p₁ p₂} ↦ by
        rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
        simp only [Equiv.ofBijective_apply, induce_adj, f]
        constructor
        · intro hadj
          obtain ⟨a, b, c, hab, hac, hbc, h1, h2⟩ := (twoTokenGraph_adj_iff K).mp hadj
          rw [tokenPair_eq_iff] at h1 h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases h2 with ⟨hx, hc⟩ | ⟨_, hc⟩
            · refine Or.inr ⟨?_, Subtype.ext hx.symm⟩
              change K.Adj y₁.1 y₂.1; rw [hc]; exact hbc
            · exact (ne_of_mem_supp hC x₁.2 y₂.2 hc.symm).elim
          · rcases h2 with ⟨hx, _⟩ | ⟨hx, hy⟩
            · exact (ne_of_mem_supp hC x₂.2 y₁.2 hx).elim
            · refine Or.inl ⟨?_, Subtype.ext hy.symm⟩
              change K.Adj x₁.1 x₂.1; rw [hx]; exact hbc
        · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · rw [tokenPair_comm (ne_of_mem_supp hC x₁.2 y₁.2),
              tokenPair_comm (ne_of_mem_supp hC x₂.2 y₁.2)]
            exact (tokenGraph_two_adj_tokenPair_left K _ _).mpr hx
          · exact (tokenGraph_two_adj_tokenPair_left K _ _).mpr hy }
  exact iso.symm

private noncomputable def boxProdIsoLeftOfCardOne {α β : Type*} (G : SimpleGraph α)
    (H : SimpleGraph β) (h1 : Nat.card β = 1) : G □ H ≃g G :=
  let _ : Subsingleton β := (Nat.card_eq_one_iff_unique.mp h1).1
  let _ : Nonempty β := (Nat.card_eq_one_iff_unique.mp h1).2
  { toFun := Prod.fst
    invFun := fun a ↦ (a, Classical.arbitrary β)
    left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {p₁ p₂} ↦ by
      simp [Subsingleton.elim p₁.2 p₂.2] }

/-- When `C₁` is an isolated vertex, the mixed sector `{C₁, C₂}` is isomorphic to
`K.induce C₂.supp`. -/
noncomputable def mixedSectorIsoRightOfCardOne {V : Type*} [Finite V] (K : SimpleGraph V)
    {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂) (h1 : Nat.card C₁.supp = 1) :
    K.twoTokenGraph.induce (sectorSet K (Sum.inr (tokenPair hC))) ≃g K.induce C₂.supp :=
  (mixedSectorIso K hC).trans
    ((boxProdComm _ _).trans (boxProdIsoLeftOfCardOne (K.induce C₂.supp) (K.induce C₁.supp) h1))

/-- When `C₂` is an isolated vertex, the mixed sector `{C₁, C₂}` is isomorphic to
`K.induce C₁.supp`. -/
noncomputable def mixedSectorIsoLeftOfCardOne {V : Type*} [Finite V] (K : SimpleGraph V)
    {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂) (h1 : Nat.card C₂.supp = 1) :
    K.twoTokenGraph.induce (sectorSet K (Sum.inr (tokenPair hC))) ≃g K.induce C₁.supp :=
  (mixedSectorIso K hC).trans (boxProdIsoLeftOfCardOne (K.induce C₁.supp) (K.induce C₂.supp) h1)

end SectorIsos

/-! ### 3. Connected Components and Occupancy Equivalence -/

section ComponentDecomposition

private lemma sectorSet_connected {V : Type*} [Finite V] (K : SimpleGraph V)
    (s : TokenSector K) : (K.twoTokenGraph.induce (sectorSet K s)).Connected := by
  classical
  cases s with
  | inl C =>
    by_cases h2 : Nat.card C.1.supp = 2
    · exact (internalSectorIsoTopFinOne K h2).connected_iff.mpr
        (completeGraph_eq_top (Fin 1) ▸ connected_top)
    · have h3 : 3 ≤ Nat.card C.1.supp := by have := C.2; omega
      have hconn : (K.induce C.1.supp).Connected := C.1.connected_toSimpleGraph
      have htok : (K.induce C.1.supp).twoTokenGraph.Connected :=
        ((K.induce C.1.supp).twoTokenGraph_connected_iff h3).mpr hconn
      exact (internalSectorIso K C).connected_iff.mpr htok
  | inr S =>
    obtain ⟨C₁, C₂, hC, hS⟩ := Finset.card_eq_two.mp S.2
    have hSeq : S = tokenPair hC := Subtype.ext (by rw [hS, val_tokenPair hC])
    rw [hSeq]
    exact (mixedSectorIso K hC).connected_iff.mpr
      (C₁.connected_toSimpleGraph.boxProd C₂.connected_toSimpleGraph)

/-- Adjacent two-token configurations lie in the same occupancy sector. -/
theorem tokenOccupancy_eq_of_adj {V : Type*} [Finite V] (K : SimpleGraph V)
    {P Q : {s : Finset V // s.card = 2}} (hadj : K.twoTokenGraph.Adj P Q) :
    tokenOccupancy K P = tokenOccupancy K Q := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, rfl⟩ := (twoTokenGraph_adj_iff K).mp hadj
  have hyz_mk : K.connectedComponentMk y = K.connectedComponentMk z :=
    ConnectedComponent.connectedComponentMk_eq_of_adj hyz
  by_cases hxy_mk : K.connectedComponentMk x = K.connectedComponentMk y
  · let C := K.connectedComponentMk x
    have hxC : x ∈ C.supp := (ConnectedComponent.mem_supp_iff C x).mpr rfl
    have hyC : y ∈ C.supp := (ConnectedComponent.mem_supp_iff C y).mpr hxy_mk.symm
    have hzC : z ∈ C.supp :=
      (ConnectedComponent.mem_supp_iff C z).mpr (hyz_mk.symm.trans hxy_mk.symm)
    have hP : ∀ w ∈ (tokenPair hxy).1, w ∈ C.supp := fun w hw ↦ by
      rw [mem_tokenPair_iff] at hw; rcases hw with rfl | rfl; exacts [hxC, hyC]
    have hQ : ∀ w ∈ (tokenPair hxz).1, w ∈ C.supp := fun w hw ↦ by
      rw [mem_tokenPair_iff] at hw; rcases hw with rfl | rfl; exacts [hxC, hzC]
    let C' : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} :=
      ⟨C, two_le_natCard_supp_of_pair hP⟩
    exact ((tokenOccupancy_eq_inl_iff K _ C').mpr hP).trans
      ((tokenOccupancy_eq_inl_iff K _ C').mpr hQ).symm
  · have hx_supp : x ∈ (K.connectedComponentMk x).supp :=
      (ConnectedComponent.mem_supp_iff _ x).mpr rfl
    have hy_supp : y ∈ (K.connectedComponentMk y).supp :=
      (ConnectedComponent.mem_supp_iff _ y).mpr rfl
    have hz_supp : z ∈ (K.connectedComponentMk y).supp :=
      (ConnectedComponent.mem_supp_iff _ z).mpr hyz_mk.symm
    have hP : tokenOccupancy K (tokenPair hxy) = Sum.inr (tokenPair hxy_mk) :=
      (tokenOccupancy_eq_inr_tokenPair_iff K _ hxy_mk).mpr ⟨x, hx_supp, y, hy_supp, hxy, rfl⟩
    have hQ : tokenOccupancy K (tokenPair hxz) = Sum.inr (tokenPair hxy_mk) :=
      (tokenOccupancy_eq_inr_tokenPair_iff K _ hxy_mk).mpr ⟨x, hx_supp, z, hz_supp, hxz, rfl⟩
    exact hP.trans hQ.symm

private lemma tokenOccupancy_eq_of_walk {V : Type*} [Finite V] (K : SimpleGraph V)
    {P Q : {s : Finset V // s.card = 2}} (p : K.twoTokenGraph.Walk P Q) :
    tokenOccupancy K P = tokenOccupancy K Q := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (tokenOccupancy_eq_of_adj K hadj).trans ih

/-- Reachable two-token configurations lie in the same occupancy sector. -/
theorem tokenOccupancy_eq_of_reachable {V : Type*} [Finite V] (K : SimpleGraph V)
    {P Q : {s : Finset V // s.card = 2}} (hr : K.twoTokenGraph.Reachable P Q) :
    tokenOccupancy K P = tokenOccupancy K Q :=
  hr.elim (fun p ↦ tokenOccupancy_eq_of_walk K p)

/-- Canonical bijection between connected components of `K.twoTokenGraph` and occupancy sectors
`TokenSector K`. -/
noncomputable def tokenComponentEquivSector {V : Type*} [Finite V] (K : SimpleGraph V) :
    K.twoTokenGraph.ConnectedComponent ≃ TokenSector K where
  toFun := ConnectedComponent.lift (tokenOccupancy K) fun _ _ p _ ↦ tokenOccupancy_eq_of_walk K p
  invFun s := K.twoTokenGraph.connectedComponentMk (sectorSet_connected K s).nonempty.some.1
  left_inv M := M.ind fun P ↦ by
    dsimp only
    rw [ConnectedComponent.lift_mk]
    set s := tokenOccupancy K P
    set Q := (sectorSet_connected K s).nonempty.some
    have hreach : (K.twoTokenGraph.induce (sectorSet K s)).Reachable Q
        ⟨P, (mem_sectorSet_iff K s P).mpr rfl⟩ :=
      (sectorSet_connected K s) Q ⟨P, (mem_sectorSet_iff K s P).mpr rfl⟩
    exact ConnectedComponent.eq.mpr
      (hreach.map (SimpleGraph.Embedding.induce (sectorSet K s)).toRelHom)
  right_inv s := by
    dsimp only
    rw [ConnectedComponent.lift_mk]
    exact (mem_sectorSet_iff K s _).mp (sectorSet_connected K s).nonempty.some.2

@[simp]
theorem tokenComponentEquivSector_apply_mk {V : Type*} [Finite V] (K : SimpleGraph V)
    (P : {s : Finset V // s.card = 2}) :
    tokenComponentEquivSector K (K.twoTokenGraph.connectedComponentMk P) = tokenOccupancy K P := by
  rfl

/-- The support of a connected component `M` of `K.twoTokenGraph` equals its corresponding
`sectorSet`. -/
theorem supp_eq_sectorSet {V : Type*} [Finite V] (K : SimpleGraph V)
    (M : K.twoTokenGraph.ConnectedComponent) :
    M.supp = sectorSet K (tokenComponentEquivSector K M) := by
  ext P
  rw [ConnectedComponent.mem_supp_iff, mem_sectorSet_iff, ← tokenComponentEquivSector_apply_mk K P]
  exact (tokenComponentEquivSector K).apply_eq_iff_eq.symm

private noncomputable def isoInduceOfEq {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (h : s = t) : G.induce s ≃g G.induce t where
  toEquiv := Set.equivOfEq h
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

/-- If `M` maps to an internal sector `C` with `Nat.card C.1.supp = 2`, then the induced
component subgraph is isomorphic to `K₁` and `M.supp` is subsingleton. -/
theorem component_iso_top_fin_one_of_eq_inl {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}}
    (hM : tokenComponentEquivSector K M = Sum.inl C) (h2 : Nat.card C.1.supp = 2) :
    Nonempty (K.twoTokenGraph.induce M.supp ≃g (⊤ : SimpleGraph (Fin 1))) ∧
      Subsingleton M.supp := by
  have heq : M.supp = sectorSet K (Sum.inl C) := hM ▸ supp_eq_sectorSet K M
  let iso : K.twoTokenGraph.induce M.supp ≃g (⊤ : SimpleGraph (Fin 1)) :=
    (isoInduceOfEq heq).trans (internalSectorIsoTopFinOne K h2)
  exact ⟨⟨iso⟩, iso.toEquiv.subsingleton⟩

/-- If `M` maps to an internal sector `C` with `3 ≤ Nat.card C.1.supp`, then the induced
component subgraph is isomorphic to `(K.induce C.1.supp).twoTokenGraph` and is Cartesian-prime.
-/
theorem component_iso_and_isCartesianPrime_of_eq_inl {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C : {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp}}
    (hM : tokenComponentEquivSector K M = Sum.inl C) (h3 : 3 ≤ Nat.card C.1.supp) :
    Nonempty (K.twoTokenGraph.induce M.supp ≃g (K.induce C.1.supp).twoTokenGraph) ∧
      (K.twoTokenGraph.induce M.supp).IsCartesianPrime := by
  have heq : M.supp = sectorSet K (Sum.inl C) := hM ▸ supp_eq_sectorSet K M
  let iso : K.twoTokenGraph.induce M.supp ≃g (K.induce C.1.supp).twoTokenGraph :=
    (isoInduceOfEq heq).trans (internalSectorIso K C)
  have hprime : (K.induce C.1.supp).twoTokenGraph.IsCartesianPrime :=
    twoTokenGraph_isCartesianPrime C.1.connected_toSimpleGraph h3
  exact ⟨⟨iso⟩, (Iso.isCartesianPrime_iff iso.symm).mp hprime⟩

/-- If `M` maps to the mixed sector `{C₁, C₂}`, then the induced component subgraph is isomorphic
to `(K.induce C₁.supp) □ (K.induce C₂.supp)`. -/
theorem component_iso_boxProd_of_eq_inr {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂)
    (hM : tokenComponentEquivSector K M = Sum.inr (tokenPair hC)) :
    Nonempty (K.twoTokenGraph.induce M.supp ≃g (K.induce C₁.supp) □ (K.induce C₂.supp)) := by
  have heq : M.supp = sectorSet K (Sum.inr (tokenPair hC)) := hM ▸ supp_eq_sectorSet K M
  exact ⟨(isoInduceOfEq heq).trans (mixedSectorIso K hC)⟩

/-- If `M` maps to the mixed sector `{C₁, C₂}` and `C₁` is an isolated vertex, then the induced
component subgraph is isomorphic to `K.induce C₂.supp`. -/
theorem component_iso_right_of_eq_inr_card_one {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂)
    (hM : tokenComponentEquivSector K M = Sum.inr (tokenPair hC)) (h1 : Nat.card C₁.supp = 1) :
    Nonempty (K.twoTokenGraph.induce M.supp ≃g K.induce C₂.supp) := by
  have heq : M.supp = sectorSet K (Sum.inr (tokenPair hC)) := hM ▸ supp_eq_sectorSet K M
  exact ⟨(isoInduceOfEq heq).trans (mixedSectorIsoRightOfCardOne K hC h1)⟩

/-- If `M` maps to the mixed sector `{C₁, C₂}` and `C₂` is an isolated vertex, then the induced
component subgraph is isomorphic to `K.induce C₁.supp`. -/
theorem component_iso_left_of_eq_inr_card_one {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂)
    (hM : tokenComponentEquivSector K M = Sum.inr (tokenPair hC)) (h1 : Nat.card C₂.supp = 1) :
    Nonempty (K.twoTokenGraph.induce M.supp ≃g K.induce C₁.supp) := by
  have heq : M.supp = sectorSet K (Sum.inr (tokenPair hC)) := hM ▸ supp_eq_sectorSet K M
  exact ⟨(isoInduceOfEq heq).trans (mixedSectorIsoLeftOfCardOne K hC h1)⟩

/-- If `M` maps to a mixed sector `{C₁, C₂}` where both components have order at least `2`, then
the induced component subgraph is not Cartesian-prime. -/
theorem not_isCartesianPrime_of_eq_inr {V : Type*} [Finite V] (K : SimpleGraph V)
    {M : K.twoTokenGraph.ConnectedComponent} {C₁ C₂ : K.ConnectedComponent} (hC : C₁ ≠ C₂)
    (hM : tokenComponentEquivSector K M = Sum.inr (tokenPair hC))
    (h1 : 2 ≤ Nat.card C₁.supp) (h2 : 2 ≤ Nat.card C₂.supp) :
    ¬ (K.twoTokenGraph.induce M.supp).IsCartesianPrime := by
  obtain ⟨iso⟩ := component_iso_boxProd_of_eq_inr K hC hM
  have hN1 : Nontrivial C₁.supp := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hN2 : Nontrivial C₂.supp := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  intro hprime
  exact not_isCartesianPrime_boxProd hN1 hN2 ((Iso.isCartesianPrime_iff iso).mp hprime)

/-- Complete dichotomy for any connected component `M` of `K.twoTokenGraph`: either `M` is an
internal sector inside a component `C` of order `≥ 2` (a single vertex if `|V(C)| = 2`, or
isomorphic to `F₂(C)` and Cartesian-prime if `|V(C)| ≥ 3`), or `M` is a mixed sector `{C₁, C₂}`
isomorphic to `C₁ □ C₂`. -/
theorem connectedComponent_twoTokenGraph_dichotomy {V : Type*} [Finite V] (K : SimpleGraph V)
    (M : K.twoTokenGraph.ConnectedComponent) :
    (∃ C : K.ConnectedComponent, 2 ≤ Nat.card C.supp ∧ M.supp = {P | ∀ v ∈ P.1, v ∈ C.supp} ∧
      ((Nat.card C.supp = 2 ∧
          Nonempty (K.twoTokenGraph.induce M.supp ≃g (⊤ : SimpleGraph (Fin 1))) ∧
          Subsingleton M.supp) ∨
        (3 ≤ Nat.card C.supp ∧
          Nonempty (K.twoTokenGraph.induce M.supp ≃g (K.induce C.supp).twoTokenGraph) ∧
          (K.twoTokenGraph.induce M.supp).IsCartesianPrime))) ∨
    (∃ C₁ C₂ : K.ConnectedComponent, C₁ ≠ C₂ ∧
      M.supp = {P | ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ huv : u ≠ v, P = tokenPair huv} ∧
      Nonempty (K.twoTokenGraph.induce M.supp ≃g (K.induce C₁.supp) □ (K.induce C₂.supp))) := by
  classical
  cases hM : tokenComponentEquivSector K M with
  | inl C =>
    refine Or.inl ⟨C.1, C.2, ?_, ?_⟩
    · rw [supp_eq_sectorSet K M, hM]
      ext P; exact mem_sectorSet_inl_iff K C P
    · by_cases h2 : Nat.card C.1.supp = 2
      · obtain ⟨hiso, hsub⟩ := component_iso_top_fin_one_of_eq_inl K hM h2
        exact Or.inl ⟨h2, hiso, hsub⟩
      · have h3 : 3 ≤ Nat.card C.1.supp := by have := C.2; omega
        obtain ⟨hiso, hprime⟩ := component_iso_and_isCartesianPrime_of_eq_inl K hM h3
        exact Or.inr ⟨h3, hiso, hprime⟩
  | inr S =>
    obtain ⟨C₁, C₂, hC, hS⟩ := Finset.card_eq_two.mp S.2
    have hSeq : S = tokenPair hC := Subtype.ext (by rw [hS, val_tokenPair hC])
    rw [hSeq] at hM
    refine Or.inr ⟨C₁, C₂, hC, ?_, component_iso_boxProd_of_eq_inr K hC hM⟩
    rw [supp_eq_sectorSet K M, hM]
    ext P; exact mem_sectorSet_inr_tokenPair_iff K hC P

end ComponentDecomposition

/-! ### 4. Component Count Formula and Step 1 Uniqueness -/

section ComponentCounting

private lemma card_nonisolate_add_card_isolate {V : Type*} [Finite V] (K : SimpleGraph V) :
    Nat.card {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} +
      Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} =
      Nat.card K.ConnectedComponent := by
  classical
  have hcomp : {C : K.ConnectedComponent // ¬ 2 ≤ Nat.card C.supp} ≃
      {C : K.ConnectedComponent // Nat.card C.supp = 1} :=
    Equiv.subtypeEquivRight fun C ↦ by
      have _ : Nonempty C.supp := C.nonempty_supp.to_subtype
      have hpos : 0 < Nat.card C.supp := Nat.card_pos
      omega
  rw [← Nat.card_congr hcomp, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl fun C : K.ConnectedComponent ↦ 2 ≤ Nat.card C.supp)

/-- Exact component count formula for the two-token graph of any finite graph `K`:
`|\pi_0(F_2(K))| = \binom{s + 1}{2} - \iota(K)`, where `s = |\pi_0(K)|` and `\iota(K)` is the
number of isolated vertices (singleton components) of `K`. -/
theorem natCard_connectedComponent_twoTokenGraph {V : Type*} [Finite V] (K : SimpleGraph V) :
    Nat.card K.twoTokenGraph.ConnectedComponent =
      (Nat.card K.ConnectedComponent + 1).choose 2 -
        Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} := by
  have hsum := card_nonisolate_add_card_isolate K
  have hcard : Nat.card K.twoTokenGraph.ConnectedComponent = Nat.card (TokenSector K) :=
    Nat.card_congr (tokenComponentEquivSector K)
  have _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  rw [hcard, TokenSector, Nat.card_sum, natCard_tokenTwo_eq_choose_two]
  have hsucc : (Nat.card K.ConnectedComponent + 1).choose 2 =
      Nat.card K.ConnectedComponent + (Nat.card K.ConnectedComponent).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

private lemma component_bounds_of_edgeSet_nonempty {V : Type*} [Finite V] (K : SimpleGraph V)
    (he : K.edgeSet.Nonempty) :
    Nat.card {C : K.ConnectedComponent // Nat.card C.supp = 1} < Nat.card K.ConnectedComponent ∧
      (Nat.card K.ConnectedComponent).choose 2 < Nat.card K.twoTokenGraph.ConnectedComponent ∧
      Nat.card K.twoTokenGraph.ConnectedComponent ≤
        (Nat.card K.ConnectedComponent + 1).choose 2 := by
  obtain ⟨e, he_mem⟩ := he
  induction e using Sym2.ind with | _ u v =>
  have huv : K.Adj u v := he_mem
  let C₀ := K.connectedComponentMk u
  have hu : u ∈ C₀.supp := (ConnectedComponent.mem_supp_iff C₀ u).mpr rfl
  have hv : v ∈ C₀.supp := ConnectedComponent.mem_supp_of_adj_mem_supp C₀ hu huv
  have hP : ∀ w ∈ (tokenPair huv.ne).1, w ∈ C₀.supp := fun w hw ↦ by
    rw [mem_tokenPair_iff] at hw; rcases hw with rfl | rfl; exacts [hu, hv]
  have _ : Nonempty {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} :=
    ⟨⟨C₀, two_le_natCard_supp_of_pair hP⟩⟩
  have hpos : 0 < Nat.card {C : K.ConnectedComponent // 2 ≤ Nat.card C.supp} := Nat.card_pos
  have hsum := card_nonisolate_add_card_isolate K
  have hcnt := natCard_connectedComponent_twoTokenGraph K
  have hsucc : (Nat.card K.ConnectedComponent + 1).choose 2 =
      Nat.card K.ConnectedComponent + (Nat.card K.ConnectedComponent).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  omega

/-- Step 1 of Theorem `thm:all`: if `K₁` and `K₂` are finite graphs of equal order `≥ 3` with
`K₁` having at least one edge and `K₁.twoTokenGraph ≃g K₂.twoTokenGraph`, then `K₁` and `K₂` have
the same number of connected components and the same number of isolated vertices. -/
theorem natCard_connectedComponent_and_isolates_eq_of_twoTokenGraph_iso
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (K₁ : SimpleGraph V₁) (K₂ : SimpleGraph V₂)
    (hcard : 3 ≤ Nat.card V₁) (heq : Nat.card V₁ = Nat.card V₂)
    (he₁ : K₁.edgeSet.Nonempty) (hiso : Nonempty (K₁.twoTokenGraph ≃g K₂.twoTokenGraph)) :
    Nat.card K₁.ConnectedComponent = Nat.card K₂.ConnectedComponent ∧
      Nat.card {C : K₁.ConnectedComponent // Nat.card C.supp = 1} =
        Nat.card {C : K₂.ConnectedComponent // Nat.card C.supp = 1} := by
  obtain ⟨φ⟩ := hiso
  have hedge : Nat.card K₁.edgeSet = Nat.card K₂.edgeSet := by
    have htok := Nat.card_congr φ.mapEdgeSet
    rw [natCard_edgeSet_twoTokenGraph, natCard_edgeSet_twoTokenGraph, ← heq] at htok
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Nat.card V₁ - 2) htok
  have he₂ : K₂.edgeSet.Nonempty := by
    have _ : Nonempty K₁.edgeSet := he₁.to_subtype
    have hpos : 0 < Nat.card K₂.edgeSet := hedge ▸ Nat.card_pos
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hpos
  obtain ⟨hι₁, hlo₁, hhi₁⟩ := component_bounds_of_edgeSet_nonempty K₁ he₁
  obtain ⟨hι₂, hlo₂, hhi₂⟩ := component_bounds_of_edgeSet_nonempty K₂ he₂
  have hcomp_eq : Nat.card K₁.twoTokenGraph.ConnectedComponent =
      Nat.card K₂.twoTokenGraph.ConnectedComponent :=
    Nat.card_congr φ.connectedComponentEquiv
  have hs_eq : Nat.card K₁.ConnectedComponent = Nat.card K₂.ConnectedComponent := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hm := Nat.choose_le_choose 2 (by omega : Nat.card K₁.ConnectedComponent + 1 ≤
        Nat.card K₂.ConnectedComponent)
      omega
    · have hm := Nat.choose_le_choose 2 (by omega : Nat.card K₂.ConnectedComponent + 1 ≤
        Nat.card K₁.ConnectedComponent)
      omega
  refine ⟨hs_eq, ?_⟩
  have hcnt₁ := natCard_connectedComponent_twoTokenGraph K₁
  have hcnt₂ := natCard_connectedComponent_twoTokenGraph K₂
  have hsucc : (Nat.card K₂.ConnectedComponent + 1).choose 2 =
      Nat.card K₂.ConnectedComponent + (Nat.card K₂.ConnectedComponent).choose 2 := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
  rw [hs_eq] at hcnt₁ hι₁
  omega

end ComponentCounting

end Papers.arxiv_2610_14135
