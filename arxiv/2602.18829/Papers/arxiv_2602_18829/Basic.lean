/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathasivam Kalithasan, Viji Z. Thomas, "On
   the decidability of the integrability of finite groups", arXiv:2602.18829 (v1),
   https://arxiv.org/abs/2602.18829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# Integrals of Groups, Minimal Generating Sets, and Omega Subgroups (`arXiv:2602.18829`)

Foundational definitions and preliminary lemmas for Sathasivam Kalithasan and Viji Z. Thomas,
*On the decidability of the integrability of finite groups*
(`02.tex`, `arXiv:2602.18829`), together with finite abelian rank
and cardinality bounds.

## Main declarations

- **Integrals and integrability** (`Papers.arxiv_2602_18829`):
  - `Papers.arxiv_2602_18829.IsIntegralOf`, `Papers.arxiv_2602_18829.isIntegralOf_def`,
    `Papers.arxiv_2602_18829.isIntegralOf_iff`, `Papers.arxiv_2602_18829.IsIntegralOf.congr`,
    `Papers.arxiv_2602_18829.isIntegralOf_congr`,
    `Papers.arxiv_2602_18829.IsIntegralOf.finite_commutator`,
    `Papers.arxiv_2602_18829.IsIntegralOf.finite_of_finite`,
    `Papers.arxiv_2602_18829.IsIntegralOf.natCard_dvd`,
    `Papers.arxiv_2602_18829.IsIntegralOf.natCard_commutator_eq`.
  - `Papers.arxiv_2602_18829.IsIntegrable`, `Papers.arxiv_2602_18829.isIntegrable_def`,
    `Papers.arxiv_2602_18829.isIntegrable_iff`,
    `Papers.arxiv_2602_18829.IsIntegralOf.isIntegrable`,
    `Papers.arxiv_2602_18829.isIntegrable_congr`.
- **Minimal generating sets and $\mu(G)$** (`Papers.arxiv_2602_18829`):
  - `Papers.arxiv_2602_18829.IsMinimalGeneratingSet`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_def`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_iff`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_iff_erase`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_empty_iff`,
    `Papers.arxiv_2602_18829.IsMinimalGeneratingSet.map_mulEquiv`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_map_mulEquiv`,
    `Papers.arxiv_2602_18829.exists_subset_isMinimalGeneratingSet`.
  - `Papers.arxiv_2602_18829.maxIrredGenCard`,
    `Papers.arxiv_2602_18829.maxIrredGenCard_def`,
    `Papers.arxiv_2602_18829.IsMinimalGeneratingSet.card_le_maxIrredGenCard`,
    `Papers.arxiv_2602_18829.maxIrredGenCard_congr`,
    `Papers.arxiv_2602_18829.maxIrredGenCard_eq_zero_of_subsingleton`,
    `Papers.arxiv_2602_18829.rank_le_maxIrredGenCard`,
    `Papers.arxiv_2602_18829.IsIntegralOf.exists_fg_integral_card_closure_le`,
    `Papers.arxiv_2602_18829.IsIntegralOf.exists_fg_integral_rank_le`,
    `Papers.arxiv_2602_18829.IsIntegrable.exists_fg_integral_rank_le`.
- **Omega subgroups and finite abelian bounds** (`Papers.arxiv_2602_18829`):
  - `Papers.arxiv_2602_18829.omegaSubgroup`, `Papers.arxiv_2602_18829.omegaSubgroup_def`,
    `Papers.arxiv_2602_18829.mem_omegaSubgroup_iff`,
    `Papers.arxiv_2602_18829.omegaSubgroup_eq_powMonoidHom_ker`,
    `Papers.arxiv_2602_18829.omegaSubgroup_zero`, `Papers.arxiv_2602_18829.omegaSubgroup_one`,
    `Papers.arxiv_2602_18829.omegaSubgroupEquiv`,
    `Papers.arxiv_2602_18829.omegaSubgroupEquiv_apply_coe`,
    `Papers.arxiv_2602_18829.omegaSubgroupEquiv_symm_apply_coe`,
    `Papers.arxiv_2602_18829.omegaSubgroup_mulEquiv_congr`,
    `Papers.arxiv_2602_18829.omegaSubgroup_le_of_dvd`.
  - `Papers.arxiv_2602_18829.natCard_le_exponent_pow_rank`,
    `Papers.arxiv_2602_18829.natCard_le_pow_rank_of_pow_eq_one`,
    `Papers.arxiv_2602_18829.natCard_omegaSubgroup_le`,
    `Papers.arxiv_2602_18829.rank_le_of_forall_inf_ne_bot`.
- **Non-vacuity and sharpness witnesses**:
  - `Papers.arxiv_2602_18829.isIntegralOf_perm_fin_five`,
    `Papers.arxiv_2602_18829.isIntegrable_alternatingGroup_fin_five`,
    `Papers.arxiv_2602_18829.isMinimalGeneratingSet_zmod_six_two_three`,
    `Papers.arxiv_2602_18829.rank_lt_maxIrredGenCard_zmod_six`,
    `Papers.arxiv_2602_18829.natCard_omegaSubgroup_zmod_four_two`,
    `Papers.arxiv_2602_18829.natCard_klein_four_eq_exponent_pow_rank`.

## Source correspondence

- `02.tex`:
  - Abstract / Introduction (lines 87, 104–115): `Papers.arxiv_2602_18829.IsIntegralOf`,
    `Papers.arxiv_2602_18829.IsIntegrable`.
  - Theorem `\label{Integral with properties}` (ii) (lines 145–153):
    `Papers.arxiv_2602_18829.IsMinimalGeneratingSet`,
    `Papers.arxiv_2602_18829.maxIrredGenCard`,
    `Papers.arxiv_2602_18829.IsIntegralOf.exists_fg_integral_card_closure_le`,
    `Papers.arxiv_2602_18829.IsIntegralOf.exists_fg_integral_rank_le`,
    `Papers.arxiv_2602_18829.IsIntegrable.exists_fg_integral_rank_le`.
  - Definition (lines 156–159): `Papers.arxiv_2602_18829.omegaSubgroup`.
  - Proof of Main Theorem (lines 270–276, rank and cardinality bounds on $\Omega_\alpha(X)$ and
    $Z(H)$): `Papers.arxiv_2602_18829.natCard_le_exponent_pow_rank`,
    `Papers.arxiv_2602_18829.natCard_omegaSubgroup_le`,
    `Papers.arxiv_2602_18829.rank_le_of_forall_inf_ne_bot`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped commutatorElement

namespace Papers.arxiv_2602_18829

universe u v w x

/-! ### 1. Integrals of groups and universe-polymorphic integrability -/

/-- A group `H` is an *integral* of a group `G` if the commutator subgroup `[H, H]` is isomorphic
to `G`. -/
def IsIntegralOf (H : Type u) (G : Type v) [Group H] [Group G] : Prop :=
  Nonempty (commutator H ≃* G)

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsIntegralOf`. -/
theorem isIntegralOf_def (H : Type u) (G : Type v) [Group H] [Group G] :
    IsIntegralOf H G = Nonempty (commutator H ≃* G) :=
  rfl

@[simp, grind =]
theorem isIntegralOf_iff {H : Type u} {G : Type v} [Group H] [Group G] :
    IsIntegralOf H G ↔ Nonempty (commutator H ≃* G) :=
  Iff.rfl

private def commutatorMulEquiv {H : Type u} {H' : Type w} [Group H] [Group H']
    (e : H ≃* H') : commutator H ≃* commutator H' :=
  (e.subgroupMap (commutator H)).trans
    (MulEquiv.subgroupCongr (map_commutator_of_surjective e.surjective))

/-- Being an integral is invariant under multiplicative group isomorphisms in both factors. -/
theorem IsIntegralOf.congr {H : Type u} {H' : Type w} {G : Type v} {G' : Type x}
    [Group H] [Group H'] [Group G] [Group G']
    (h : IsIntegralOf H G) (eH : H ≃* H') (eG : G ≃* G') : IsIntegralOf H' G' := by
  obtain ⟨e⟩ := h
  exact ⟨(commutatorMulEquiv eH.symm).trans (e.trans eG)⟩

/-- Being an integral is preserved by multiplicative group isomorphisms in both arguments. -/
theorem isIntegralOf_congr {H : Type u} {H' : Type w} {G : Type v} {G' : Type x}
    [Group H] [Group H'] [Group G] [Group G']
    (eH : H ≃* H') (eG : G ≃* G') : IsIntegralOf H G ↔ IsIntegralOf H' G' :=
  ⟨fun h ↦ h.congr eH eG, fun h ↦ h.congr eH.symm eG.symm⟩

/-- If `H` is an integral of a finite group `G`, then `commutator H` is finite. -/
theorem IsIntegralOf.finite_commutator {H : Type u} {G : Type v} [Group H] [Group G] [Finite G]
    (h : IsIntegralOf H G) : Finite (commutator H) := by
  obtain ⟨e⟩ := h
  exact Finite.of_equiv G e.symm.toEquiv

/-- If a finite group `H` is an integral of `G`, then `G` is finite. -/
theorem IsIntegralOf.finite_of_finite {H : Type u} {G : Type v} [Group H] [Group G] [Finite H]
    (h : IsIntegralOf H G) : Finite G := by
  obtain ⟨e⟩ := h
  exact Finite.of_equiv (commutator H) e.toEquiv

/-- If `H` is an integral of `G`, then `Nat.card G ∣ Nat.card H`. -/
theorem IsIntegralOf.natCard_dvd {H : Type u} {G : Type v} [Group H] [Group G]
    (h : IsIntegralOf H G) : Nat.card G ∣ Nat.card H := by
  obtain ⟨e⟩ := h
  rw [← Nat.card_congr e.toEquiv]
  exact Subgroup.card_subgroup_dvd_card (commutator H)

/-- If `H` is an integral of `G`, then `Nat.card (commutator H) = Nat.card G`. -/
theorem IsIntegralOf.natCard_commutator_eq {H : Type u} {G : Type v} [Group H] [Group G]
    (h : IsIntegralOf H G) : Nat.card (commutator H) = Nat.card G := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.toEquiv

/-- A group `G` is *integrable* if it is isomorphic to the commutator subgroup of some group `H`
in the same universe. -/
def IsIntegrable (G : Type u) [Group G] : Prop :=
  ∃ (H : Type u) (_ : Group H), IsIntegralOf H G

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsIntegrable`. -/
theorem isIntegrable_def (G : Type u) [Group G] :
    IsIntegrable G = ∃ (H : Type u) (_ : Group H), IsIntegralOf H G :=
  rfl

@[simp, grind =]
theorem isIntegrable_iff {G : Type u} [Group G] :
    IsIntegrable G ↔ ∃ (H : Type u) (_ : Group H), IsIntegralOf H G :=
  Iff.rfl

private theorem small_closure_of_small {H : Type v} [Group H] {s : Set H}
    [Small.{u} s] : Small.{u} (Subgroup.closure s) := by
  let f : s → Subgroup.closure s := fun x ↦ ⟨x.1, Subgroup.subset_closure x.2⟩
  have hrange : Set.range f = Subtype.val ⁻¹' s := by
    ext ⟨y, hy⟩
    simp [f]
  have hcl : Subgroup.closure (Set.range f) = ⊤ := by
    rw [hrange]
    exact Subgroup.closure_preimage_eq_top s
  have hsurj : Function.Surjective (FreeGroup.lift f) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hcl
  have : Small.{u} (FreeGroup s) :=
    small_of_surjective (f := FreeGroup.mk) fun x ↦ Quot.inductionOn x fun L ↦ ⟨L, rfl⟩
  exact small_of_surjective hsurj

private theorem isIntegralOf_of_closure_subset_commutator {H : Type v} {G : Type u}
    [Group H] [Group G] (e : commutator H ≃* G) {H₁ : Subgroup H}
    {C : Set (commutator H)} (hC : Subgroup.closure C = ⊤)
    (hmem : ∀ c ∈ C, c.1 ∈ ⁅H₁, H₁⁆) :
    IsIntegralOf H₁ G := by
  have hcomm_eq : ⁅H₁, H₁⁆ = commutator H := by
    refine le_antisymm ?_ ?_
    · rw [_root_.commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    · calc
        commutator H = Subgroup.map (commutator H).subtype ⊤ := by
          rw [Subgroup.map_top, (commutator H).range_subtype]
        _ = Subgroup.closure (Subtype.val '' C) := by
          rw [← hC, MonoidHom.map_closure, Subgroup.coe_subtype]
        _ ≤ ⁅H₁, H₁⁆ := (Subgroup.closure_le _).2 fun _ ⟨c, hc, hce⟩ ↦ hce ▸ hmem c hc
  have hmap : (commutator H₁).map H₁.subtype = commutator H := by
    rw [Subgroup.map_subtype_commutator, hcomm_eq]
  exact ⟨((commutator H₁).equivMapOfInjective H₁.subtype H₁.subtype_injective).trans
    (MulEquiv.subgroupCongr hmap) |>.trans e⟩

/-- Any group `G : Type u` admitting an integral `H : Type v` in an arbitrary universe is
integrable (admits an integral in `Type u`). -/
theorem IsIntegralOf.isIntegrable {H : Type v} {G : Type u} [Group H] [Group G]
    (h : IsIntegralOf H G) : IsIntegrable G := by
  obtain ⟨e⟩ := h
  let W := {x : commutator H // ∃ u v : H, ⁅u, v⁆ = x.1}
  have hinj : Function.Injective (fun w : W ↦ e w.1) :=
    e.injective.comp Subtype.coe_injective
  have : Small.{u} W := small_of_injective hinj
  choose a b hab using fun w : W ↦ w.2
  let s : Set H := Set.range a ∪ Set.range b
  let H₁ := Subgroup.closure s
  have : Small.{u} s := by
    refine small_of_surjective (f := Sum.elim (fun w ↦ ⟨a w, .inl ⟨w, rfl⟩⟩)
      (fun w ↦ ⟨b w, .inr ⟨w, rfl⟩⟩)) ?_
    rintro ⟨y, ⟨w, rfl⟩ | ⟨w, rfl⟩⟩
    · exact ⟨.inl w, rfl⟩
    · exact ⟨.inr w, rfl⟩
  have : Small.{u} H₁ := small_closure_of_small
  let C : Set (commutator H) := {x : commutator H | ∃ u v : H, ⁅u, v⁆ = x.1}
  have hC : Subgroup.closure C = ⊤ := by
    apply Subgroup.map_injective (commutator H).subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, (commutator H).range_subtype]
    conv_rhs => rw [_root_.commutator_eq_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨u, v, huv⟩, rfl⟩
      exact ⟨u, v, huv⟩
    · rintro ⟨u, v, rfl⟩
      exact ⟨⟨⁅u, v⁆, Subgroup.commutator_mem_commutator trivial trivial⟩, ⟨u, v, rfl⟩, rfl⟩
  have hint₁ : IsIntegralOf H₁ G := by
    refine isIntegralOf_of_closure_subset_commutator e hC ?_
    rintro x ⟨u, v, huv⟩
    let w : W := ⟨x, u, v, huv⟩
    rw [← hab w]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.subset_closure (.inl ⟨w, rfl⟩))
      (Subgroup.subset_closure (.inr ⟨w, rfl⟩))
  exact ⟨Shrink.{u} H₁, inferInstance, hint₁.congr Shrink.mulEquiv.symm (MulEquiv.refl G)⟩

/-- Integrability is invariant under multiplicative group isomorphisms across universes. -/
theorem isIntegrable_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : IsIntegrable G ↔ IsIntegrable G' :=
  ⟨fun ⟨H, _, hH⟩ ↦ (hH.congr (MulEquiv.refl H) e).isIntegrable,
    fun ⟨H, _, hH⟩ ↦ (hH.congr (MulEquiv.refl H) e.symm).isIntegrable⟩

/-! ### 2. Minimal generating sets and maximal irreducible generating cardinality -/

/-- A `Finset G` is a *minimal generating set* (irredundant generating set) of `G` if it generates
`G` and no proper subset obtained by removing an element generates `G`. -/
def IsMinimalGeneratingSet {G : Type*} [Group G] (S : Finset G) : Prop :=
  Subgroup.closure (S : Set G) = ⊤ ∧ ∀ g ∈ S, Subgroup.closure ((S : Set G) \ {g}) ≠ ⊤

/-- Definitional unfolding of `Papers.arxiv_2602_18829.IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_def {G : Type*} [Group G] (S : Finset G) :
    IsMinimalGeneratingSet S =
      (Subgroup.closure (S : Set G) = ⊤ ∧
        ∀ g ∈ S, Subgroup.closure ((S : Set G) \ {g}) ≠ ⊤) :=
  rfl

@[simp, grind =]
theorem isMinimalGeneratingSet_iff {G : Type*} [Group G] {S : Finset G} :
    IsMinimalGeneratingSet S ↔
      Subgroup.closure (S : Set G) = ⊤ ∧ ∀ g ∈ S, Subgroup.closure ((S : Set G) \ {g}) ≠ ⊤ :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2602_18829.IsMinimalGeneratingSet` using
`Finset.erase`. -/
theorem isMinimalGeneratingSet_iff_erase {G : Type*} [Group G] [DecidableEq G] {S : Finset G} :
    IsMinimalGeneratingSet S ↔
      Subgroup.closure (S : Set G) = ⊤ ∧
        ∀ g ∈ S, Subgroup.closure ((S.erase g : Finset G) : Set G) ≠ ⊤ := by
  refine and_congr_right' (forall₂_congr fun g _ ↦ not_congr ?_)
  rw [Finset.coe_erase]

/-- The empty set is a minimal generating set of `G` iff `G` is a subsingleton. -/
theorem isMinimalGeneratingSet_empty_iff {G : Type*} [Group G] :
    IsMinimalGeneratingSet (∅ : Finset G) ↔ Subsingleton G := by
  rw [isMinimalGeneratingSet_iff, Finset.coe_empty, Subgroup.closure_empty]
  simp [subsingleton_iff_bot_eq_top]

/-- Pushing a minimal generating set forward along a group isomorphism yields a minimal
generating set. -/
theorem IsMinimalGeneratingSet.map_mulEquiv {G H : Type*} [Group G] [Group H]
    {S : Finset G} (hS : IsMinimalGeneratingSet S) (e : G ≃* H) :
    IsMinimalGeneratingSet (S.map e.toEquiv.toEmbedding) := by
  rw [isMinimalGeneratingSet_iff] at hS ⊢
  have htop_map : ∀ s : Set G,
      Subgroup.closure (e '' s) = ⊤ ↔ Subgroup.closure s = ⊤ := fun s ↦ by
    change Subgroup.closure ((e : G →* H) '' s) = ⊤ ↔ Subgroup.closure s = ⊤
    rw [← MonoidHom.map_closure]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ e.surjective]⟩
    have hback := congrArg (Subgroup.map (e.symm : H →* G)) h
    simpa [Subgroup.map_map,
      Subgroup.map_top_of_surjective (e.symm : H →* G) e.symm.surjective] using hback
  refine ⟨?_, fun h hh ↦ ?_⟩
  · simpa [Finset.coe_map, htop_map] using hS.1
  · obtain ⟨g, hgS, hg_eq⟩ := Finset.mem_map.mp hh
    subst hg_eq
    have himg : ((S.map e.toEquiv.toEmbedding : Finset H) : Set H) \
        {e.toEquiv.toEmbedding g} = e '' ((S : Set G) \ {g}) := by
      ext x
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding,
        Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hne⟩
        exact ⟨a, ⟨ha, fun hga ↦ hne (congrArg e hga)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, fun hga ↦ hne (e.injective hga)⟩
    change Subgroup.closure (((S.map e.toEquiv.toEmbedding : Finset H) : Set H) \
        {e.toEquiv.toEmbedding g}) ≠ ⊤
    exact fun htop ↦ hS.2 g hgS ((htop_map _).mp (himg ▸ htop))

/-- Mapping a finset along a group isomorphism preserves
`Papers.arxiv_2602_18829.IsMinimalGeneratingSet`. -/
theorem isMinimalGeneratingSet_map_mulEquiv {G H : Type*} [Group G] [Group H]
    {S : Finset G} (e : G ≃* H) :
    IsMinimalGeneratingSet (S.map e.toEquiv.toEmbedding) ↔ IsMinimalGeneratingSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hback := h.map_mulEquiv e.symm
  have heq : (S.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = S := by
    ext x
    simp
  rwa [heq] at hback

/-- Every finite generating set `S` of `G` contains a minimal generating subset `T ⊆ S`. -/
theorem exists_subset_isMinimalGeneratingSet {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ T ⊆ S, IsMinimalGeneratingSet T := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.card = n := ⟨S.card, rfl⟩
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hmin : IsMinimalGeneratingSet S
    · exact ⟨S, Finset.Subset.refl S, hmin⟩
    · rw [isMinimalGeneratingSet_iff_erase] at hmin
      push Not at hmin
      obtain ⟨g, hgS, hg_top⟩ := hmin hS
      obtain ⟨T, hTS, hTmin⟩ :=
        ih (S.erase g).card (hn ▸ Finset.card_erase_lt_of_mem hgS) hg_top rfl
      exact ⟨T, hTS.trans (Finset.erase_subset g S), hTmin⟩

/-- The maximal cardinality $\mu(G)$ of a minimal (irredundant) generating set of `G`. -/
noncomputable def maxIrredGenCard (G : Type*) [Group G] : ℕ :=
  sSup {n : ℕ | ∃ S : Finset G, IsMinimalGeneratingSet S ∧ S.card = n}

/-- Definitional unfolding of `Papers.arxiv_2602_18829.maxIrredGenCard`. -/
theorem maxIrredGenCard_def (G : Type*) [Group G] :
    maxIrredGenCard G =
      sSup {n : ℕ | ∃ S : Finset G, IsMinimalGeneratingSet S ∧ S.card = n} :=
  rfl

private theorem bddAbove_maxIrredGenCard (G : Type*) [Group G] [Finite G] :
    BddAbove {n : ℕ | ∃ S : Finset G, IsMinimalGeneratingSet S ∧ S.card = n} := by
  cases nonempty_fintype G
  refine ⟨Fintype.card G, ?_⟩
  rintro n ⟨S, -, rfl⟩
  exact S.card_le_univ

/-- In a finite group `G`, the cardinality of any minimal generating set is at most
`maxIrredGenCard G`. -/
theorem IsMinimalGeneratingSet.card_le_maxIrredGenCard {G : Type*} [Group G] [Finite G]
    {S : Finset G} (hS : IsMinimalGeneratingSet S) : S.card ≤ maxIrredGenCard G :=
  le_csSup (bddAbove_maxIrredGenCard G) ⟨S, hS, rfl⟩

/-- Multiplicative group isomorphisms preserve `Papers.arxiv_2602_18829.maxIrredGenCard`. -/
theorem maxIrredGenCard_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    maxIrredGenCard G = maxIrredGenCard H := by
  rw [maxIrredGenCard_def, maxIrredGenCard_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S.map e.toEquiv.toEmbedding, hS.map_mulEquiv e, Finset.card_map _⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T.map e.symm.toEquiv.toEmbedding, hT.map_mulEquiv e.symm, Finset.card_map _⟩

/-- On a subsingleton group `G`, `maxIrredGenCard G = 0`. -/
@[nontriviality]
theorem maxIrredGenCard_eq_zero_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    maxIrredGenCard G = 0 := by
  rw [maxIrredGenCard_def]
  refine le_zero_iff.mp
    (csSup_le ⟨0, ∅, isMinimalGeneratingSet_empty_iff.mpr inferInstance, rfl⟩ ?_)
  rintro n ⟨S, hS, rfl⟩
  by_contra hne
  have hpos : 0 < S.card := Nat.lt_of_not_ge hne
  obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
  exact (isMinimalGeneratingSet_iff.mp hS).2 g hg (Subsingleton.elim _ _)

/-- In a finite group `G`, the minimal generator rank `Group.rank G` is at most
`maxIrredGenCard G`. -/
theorem rank_le_maxIrredGenCard {G : Type*} [Group G] [Finite G] :
    Group.rank G ≤ maxIrredGenCard G := by
  classical
  cases nonempty_fintype G
  have huniv : Subgroup.closure ((Finset.univ : Finset G) : Set G) = ⊤ := by
    rw [Finset.coe_univ, Subgroup.closure_univ]
  obtain ⟨T, -, hTmin⟩ := exists_subset_isMinimalGeneratingSet huniv
  exact (Group.rank_le (isMinimalGeneratingSet_iff.mp hTmin).1).trans
    hTmin.card_le_maxIrredGenCard

/-- Given an integral `H` of a finite group `G`, there exists a finite subset `T : Finset H` of
cardinality at most `2 * maxIrredGenCard G` whose generated subgroup `Subgroup.closure T` is an
integral of `G`. -/
theorem IsIntegralOf.exists_fg_integral_card_closure_le {H : Type v} {G : Type u}
    [Group H] [Group G] [Finite G] (h : IsIntegralOf H G) :
    ∃ T : Finset H, T.card ≤ 2 * maxIrredGenCard G ∧
      IsIntegralOf (Subgroup.closure (T : Set H)) G := by
  classical
  have : Finite (commutator H) := h.finite_commutator
  obtain ⟨e⟩ := h
  cases nonempty_fintype (commutator H)
  let C₀ : Finset (commutator H) :=
    Finset.univ.filter fun x : commutator H ↦ ∃ u v : H, ⁅u, v⁆ = x.1
  have hC₀ : Subgroup.closure (C₀ : Set (commutator H)) = ⊤ := by
    apply Subgroup.map_injective (commutator H).subtype_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, (commutator H).range_subtype]
    conv_rhs => rw [_root_.commutator_eq_closure]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · rintro ⟨u, v, rfl⟩
      exact ⟨⟨⁅u, v⁆, Subgroup.commutator_mem_commutator trivial trivial⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, rfl⟩, rfl⟩
  obtain ⟨C, hCC₀, hCmin⟩ := exists_subset_isMinimalGeneratingSet hC₀
  have hC_card : C.card ≤ maxIrredGenCard G := by
    have hmap := (hCmin.map_mulEquiv e).card_le_maxIrredGenCard
    simpa [Finset.card_map] using hmap
  have hcomm_rep : ∀ c : C, ∃ u v : H, ⁅u, v⁆ = c.1.1 := fun c ↦
    (Finset.mem_filter.mp (hCC₀ c.2)).2
  choose a b hab using hcomm_rep
  let T : Finset H := C.attach.image a ∪ C.attach.image b
  refine ⟨T, ?_, ?_⟩
  · calc
      T.card ≤ (C.attach.image a).card + (C.attach.image b).card := Finset.card_union_le _ _
      _ ≤ C.attach.card + C.attach.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * C.card := by rw [Finset.card_attach, two_mul]
      _ ≤ 2 * maxIrredGenCard G := Nat.mul_le_mul_left 2 hC_card
  · refine isIntegralOf_of_closure_subset_commutator e (isMinimalGeneratingSet_iff.mp hCmin).1 ?_
    intro c hc
    rw [← hab ⟨c, hc⟩]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.subset_closure (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)))
      (Subgroup.subset_closure (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)))

/-- Given an integral `H : Type v` of a finite group `G : Type u`, there exists a finitely
generated integral `H₁ : Type u` of `G` with `Group.rank H₁ ≤ 2 * maxIrredGenCard G`. -/
theorem IsIntegralOf.exists_fg_integral_rank_le {H : Type v} {G : Type u}
    [Group H] [Group G] [Finite G] (h : IsIntegralOf H G) :
    ∃ (H₁ : Type u) (_ : Group H₁) (_ : Group.FG H₁),
      IsIntegralOf H₁ G ∧ Group.rank H₁ ≤ 2 * maxIrredGenCard G := by
  obtain ⟨T, hTcard, hTint⟩ := h.exists_fg_integral_card_closure_le
  let Hsub := Subgroup.closure (T : Set H)
  have : Group.FG Hsub := inferInstance
  have hrank : Group.rank Hsub ≤ 2 * maxIrredGenCard G :=
    (Subgroup.rank_closure_finset_le_card T).trans hTcard
  obtain ⟨n, ⟨eT⟩⟩ := Finite.exists_equiv_fin (T : Set H)
  have : Small.{u} (T : Set H) := small_map eT
  have : Small.{u} Hsub := small_closure_of_small
  let e : Shrink.{u} Hsub ≃* Hsub := Shrink.mulEquiv
  have : Group.FG (Shrink.{u} Hsub) :=
    Group.fg_of_surjective (f := (e.symm : Hsub →* Shrink.{u} Hsub)) e.symm.surjective
  refine ⟨Shrink.{u} Hsub, inferInstance, inferInstance,
    hTint.congr e.symm (MulEquiv.refl G), ?_⟩
  rwa [Group.rank_congr e]

/-- Every integrable finite group `G` admits a finitely generated integral `H` with
`Group.rank H ≤ 2 * maxIrredGenCard G`. -/
theorem IsIntegrable.exists_fg_integral_rank_le {G : Type u} [Group G] [Finite G]
    (h : IsIntegrable G) :
    ∃ (H : Type u) (_ : Group H) (_ : Group.FG H),
      IsIntegralOf H G ∧ Group.rank H ≤ 2 * maxIrredGenCard G := by
  obtain ⟨H₀, _, hH₀⟩ := h
  exact hH₀.exists_fg_integral_rank_le

/-! ### 3. Omega subgroups and finite abelian rank and cardinality bounds -/

/-- The `$m$-omega subgroup` $\Omega_m(A) = \{a \in A \mid a^m = 1\}$ of a commutative group `A`. -/
def omegaSubgroup (A : Type*) [CommGroup A] (m : ℕ) : Subgroup A where
  carrier := {a : A | a ^ m = 1}
  mul_mem' ha hb := (mul_pow _ _ _).trans (by
    rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, one_mul])
  one_mem' := one_pow m
  inv_mem' ha := (inv_pow _ _).trans (by rw [Set.mem_ofPred_eq.mp ha, inv_one])

/-- Definitional unfolding of `Papers.arxiv_2602_18829.omegaSubgroup`. -/
theorem omegaSubgroup_def (A : Type*) [CommGroup A] (m : ℕ) :
    (omegaSubgroup A m : Set A) = {a : A | a ^ m = 1} :=
  rfl

@[simp, grind =]
theorem mem_omegaSubgroup_iff {A : Type*} [CommGroup A] {m : ℕ} {a : A} :
    a ∈ omegaSubgroup A m ↔ a ^ m = 1 :=
  Iff.rfl

/-- `Papers.arxiv_2602_18829.omegaSubgroup A m` equals the kernel of `powMonoidHom m`. -/
theorem omegaSubgroup_eq_powMonoidHom_ker (A : Type*) [CommGroup A] (m : ℕ) :
    omegaSubgroup A m = (powMonoidHom (α := A) m).ker := by
  ext a
  simp

@[simp]
theorem omegaSubgroup_zero {A : Type*} [CommGroup A] : omegaSubgroup A 0 = ⊤ := by
  ext a
  simp

@[simp]
theorem omegaSubgroup_one {A : Type*} [CommGroup A] : omegaSubgroup A 1 = ⊥ := by
  ext a
  simp

/-- A multiplicative equivalence `e : A ≃* B` restricts to
`omegaSubgroup A m ≃* omegaSubgroup B m`. -/
def omegaSubgroupEquiv {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (m : ℕ) : omegaSubgroup A m ≃* omegaSubgroup B m where
  toFun x := ⟨e x.1, mem_omegaSubgroup_iff.mpr <| by
    rw [← map_pow, mem_omegaSubgroup_iff.mp x.2, map_one]⟩
  invFun x := ⟨e.symm x.1, mem_omegaSubgroup_iff.mpr <| by
    rw [← map_pow, mem_omegaSubgroup_iff.mp x.2, map_one]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv x := Subtype.ext (e.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)

@[simp]
theorem omegaSubgroupEquiv_apply_coe {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (m : ℕ) (x : omegaSubgroup A m) :
    (omegaSubgroupEquiv e m x : B) = e x.1 :=
  rfl

@[simp]
theorem omegaSubgroupEquiv_symm_apply_coe {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (m : ℕ) (x : omegaSubgroup B m) :
    ((omegaSubgroupEquiv e m).symm x : A) = e.symm x.1 :=
  rfl

/-- Multiplicative group isomorphisms carry `omegaSubgroup A m` onto `omegaSubgroup B m`. -/
theorem omegaSubgroup_mulEquiv_congr {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (m : ℕ) :
    (omegaSubgroup A m).map (e : A →* B) = omegaSubgroup B m := by
  ext b
  simp only [Subgroup.mem_map, MonoidHom.coe_ofClass, mem_omegaSubgroup_iff]
  refine ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (map_pow e a m).symm.trans (by rw [ha, map_one]), fun hb ↦ ?_⟩
  refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
  rw [← map_pow, hb, map_one]

/-- If `m ∣ n`, then `omegaSubgroup A m ≤ omegaSubgroup A n`. -/
theorem omegaSubgroup_le_of_dvd {A : Type*} [CommGroup A] {m n : ℕ} (hmn : m ∣ n) :
    omegaSubgroup A m ≤ omegaSubgroup A n := by
  rcases hmn with ⟨k, rfl⟩
  intro a ha
  rw [mem_omegaSubgroup_iff, pow_mul, mem_omegaSubgroup_iff.mp ha, one_pow]

private theorem pow_mod_eq_of_pow_eq_one {A : Type*} [Monoid A] {x : A} {m : ℕ}
    (hm : x ^ m = 1) (n : ℕ) : x ^ (n % m) = x ^ n := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hm, one_pow, one_mul]

private theorem natCard_le_pow_card_of_closure_finset {A : Type*} [CommGroup A]
    [Finite A] {S : Finset A} (hS : Subgroup.closure (S : Set A) = ⊤) :
    Nat.card A ≤ Monoid.exponent A ^ S.card := by
  classical
  let e := Monoid.exponent A
  have he_pos : 0 < e := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hrep : ∀ x : A, ∃ f : S → Fin e, ∏ s : S, s.1 ^ (f s).1 = x := by
    intro x
    have hx : x ∈ Subgroup.closure (S : Set A) := hS ▸ trivial
    refine Subgroup.closure_induction
      (p := fun y _ ↦ ∃ f : S → Fin e, ∏ s : S, s.1 ^ (f s).1 = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨fun s ↦ if s = ⟨y, hy⟩ then ⟨1 % e, Nat.mod_lt 1 he_pos⟩ else ⟨0, he_pos⟩, ?_⟩
      rw [Finset.prod_eq_single ⟨y, hy⟩]
      · simp only [↓reduceIte]
        simpa using pow_mod_eq_of_pow_eq_one (Monoid.pow_exponent_eq_one y) 1
      · intro s _ hs
        simp [hs]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · exact ⟨fun _ ↦ ⟨0, he_pos⟩, by simp⟩
    · rintro y₁ y₂ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
      refine ⟨fun s ↦ ⟨((f₁ s).1 + (f₂ s).1) % e, Nat.mod_lt _ he_pos⟩, ?_⟩
      calc
        ∏ s : S, s.1 ^ (((f₁ s).1 + (f₂ s).1) % e)
            = ∏ s : S, (s.1 ^ (f₁ s).1 * s.1 ^ (f₂ s).1) := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [pow_mod_eq_of_pow_eq_one (Monoid.pow_exponent_eq_one s.1), pow_add]
        _ = (∏ s : S, s.1 ^ (f₁ s).1) * (∏ s : S, s.1 ^ (f₂ s).1) := Finset.prod_mul_distrib
        _ = y₁ * y₂ := by rw [hf₁, hf₂]
    · rintro y _ ⟨f, hf⟩
      refine ⟨fun s ↦ ⟨(e - (f s).1) % e, Nat.mod_lt _ he_pos⟩, ?_⟩
      refine inv_eq_of_mul_eq_one_left ?_ |>.symm
      rw [← hf, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun s _ ↦ ?_
      rw [pow_mod_eq_of_pow_eq_one (Monoid.pow_exponent_eq_one s.1), ← pow_add,
        Nat.sub_add_cancel (f s).2.le, Monoid.pow_exponent_eq_one]
  have hsurj : Function.Surjective (fun f : S → Fin e ↦ ∏ s : S, s.1 ^ (f s).1) := hrep
  calc
    Nat.card A ≤ Nat.card (S → Fin e) := Nat.card_le_card_of_surjective _ hsurj
    _ = e ^ S.card := by simp [Nat.card_eq_fintype_card]

/-- For every finite commutative group `A`, `Nat.card A ≤ Monoid.exponent A ^ Group.rank A`. -/
theorem natCard_le_exponent_pow_rank {A : Type*} [CommGroup A] [Finite A] :
    Nat.card A ≤ Monoid.exponent A ^ Group.rank A := by
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec A
  exact hScard ▸ natCard_le_pow_card_of_closure_finset hScl

/-- If every element of a finite commutative group `A` satisfies `a ^ m = 1` with `0 < m`, then
`Nat.card A ≤ m ^ Group.rank A`. -/
theorem natCard_le_pow_rank_of_pow_eq_one {A : Type*} [CommGroup A] [Finite A] {m : ℕ}
    (hm : 0 < m) (hpow : ∀ a : A, a ^ m = 1) :
    Nat.card A ≤ m ^ Group.rank A := by
  have hdvd : Monoid.exponent A ∣ m := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
  exact natCard_le_exponent_pow_rank.trans (Nat.pow_le_pow_left (Nat.le_of_dvd hm hdvd) _)

/-- For a finite commutative group `A` and positive `m : ℕ`,
`Nat.card (omegaSubgroup A m) ≤ m ^ Group.rank A`. -/
theorem natCard_omegaSubgroup_le {A : Type*} [CommGroup A] [Finite A] {m : ℕ} (hm : 0 < m) :
    Nat.card (omegaSubgroup A m) ≤ m ^ Group.rank A := by
  let f : A →* A := powMonoidHom m
  have hker_eq : omegaSubgroup A m = f.ker := omegaSubgroup_eq_powMonoidHom_ker A m
  have hcard_ker : Nat.card (omegaSubgroup A m) = Nat.card (A ⧸ f.range) := by
    have e1 := QuotientGroup.quotientKerEquivRange f
    have hmul1 : Nat.card f.ker * Nat.card f.range = Nat.card A := by
      rw [← Nat.card_congr e1.toEquiv]
      exact Subgroup.card_mul_index f.ker
    have hmul2 : Nat.card f.range * Nat.card (A ⧸ f.range) = Nat.card A := by
      rw [← Subgroup.index_eq_card]
      exact Subgroup.card_mul_index f.range
    have hpos : 0 < Nat.card f.range := Nat.card_pos
    rw [hker_eq]
    nlinarith
  have hpow_q : ∀ q : A ⧸ f.range, q ^ m = 1 := fun q ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective f.range q
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨a, rfl⟩
  have hrank_q : Group.rank (A ⧸ f.range) ≤ Group.rank A :=
    Group.rank_le_of_surjective (QuotientGroup.mk' f.range) (QuotientGroup.mk'_surjective f.range)
  rw [hcard_ker]
  exact (natCard_le_pow_rank_of_pow_eq_one hm hpow_q).trans (Nat.pow_le_pow_right hm hrank_q)

private def omegaSubgroupPiEquiv {ι : Type*} (G : ι → Type*) [∀ i, CommGroup (G i)] (m : ℕ) :
    omegaSubgroup (∀ i, G i) m ≃* ∀ i, omegaSubgroup (G i) m where
  toFun x i := ⟨x.1 i, mem_omegaSubgroup_iff.mpr <| congrFun (mem_omegaSubgroup_iff.mp x.2) i⟩
  invFun x := ⟨fun i ↦ (x i).1, mem_omegaSubgroup_iff.mpr <| funext fun i ↦
    mem_omegaSubgroup_iff.mp (x i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem natCard_omegaSubgroup_prime_le_pow_rank {B : Type*} [CommGroup B] [Finite B]
    {q : ℕ} (hq : q.Prime) : Nat.card (omegaSubgroup B q) ≤ q ^ Group.rank B :=
  natCard_omegaSubgroup_le hq.pos

private theorem rank_pi_multiplicative_primePow_le {I : Type*} [Fintype I]
    (p e : I → ℕ) (hp : ∀ i, (p i).Prime)
    [Group.FG (∀ i : I, Multiplicative (ZMod (p i ^ e i)))] :
    Group.rank (∀ i : I, Multiplicative (ZMod (p i ^ e i))) ≤
      (Finset.univ.image p).sup fun q ↦ (Finset.univ.filter fun i : I ↦ p i = q).card := by
  classical
  let P : Finset ℕ := Finset.univ.image p
  let bucket (q : ℕ) : Finset I := Finset.univ.filter fun i : I ↦ p i = q
  let r : ℕ := P.sup fun q ↦ (bucket q).card
  have hbucket_le : ∀ q ∈ P, (bucket q).card ≤ r := fun q hq ↦
    Finset.le_sup (f := fun q ↦ (bucket q).card) hq
  let enum_p (i : I) : Fin r :=
    let hiP : p i ∈ P := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    let hib : i ∈ bucket (p i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    Fin.castLE (hbucket_le (p i) hiP) ((bucket (p i)).equivFin ⟨i, hib⟩)
  have henum_inj : ∀ i j : I, p i = p j → enum_p i = enum_p j → i = j := by
    intro i j hpij heq
    have hval : ((bucket (p i)).equivFin
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
      ((bucket (p j)).equivFin
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 :=
      congrArg Fin.val heq
    have hcast : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (x : I) (hx₁ : x ∈ bucket q₁) (hx₂ : x ∈ bucket q₂),
        ((bucket q₁).equivFin ⟨x, hx₁⟩).1 = ((bucket q₂).equivFin ⟨x, hx₂⟩).1 := by
      rintro q₁ _ rfl x hx₁ hx₂
      rfl
    have hj_mem : j ∈ bucket (p i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpij.symm⟩
    have hval' : ((bucket (p i)).equivFin
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).1 =
      ((bucket (p i)).equivFin ⟨j, hj_mem⟩).1 :=
      hval.trans (hcast hpij.symm j _ hj_mem)
    exact congrArg Subtype.val ((bucket (p i)).equivFin.injective (Fin.ext hval'))
  let g (k : Fin r) : ∀ i : I, Multiplicative (ZMod (p i ^ e i)) :=
    fun i ↦ Multiplicative.ofAdd (if enum_p i = k then (1 : ZMod (p i ^ e i)) else 0)
  let S : Finset (∀ i : I, Multiplicative (ZMod (p i ^ e i))) := Finset.univ.image g
  have hS : Subgroup.closure (S : Set (∀ i : I, Multiplicative (ZMod (p i ^ e i)))) = ⊤ := by
    have hsingle : ∀ j₀ : I,
        (fun j : I ↦ Multiplicative.ofAdd (if j = j₀ then (1 : ZMod (p j ^ e j)) else 0)) ∈
          Subgroup.closure (S : Set (∀ i : I, Multiplicative (ZMod (p i ^ e i)))) := by
      intro j₀
      let diff := Finset.univ.filter fun j : I ↦ p j ≠ p j₀
      let M : ℕ := ∏ j ∈ diff, p j ^ e j
      have hcop : Nat.Coprime M (p j₀ ^ e j₀) := by
        refine Nat.coprime_prod_left_iff.mpr fun j hj ↦ ?_
        have hne_p : p j ≠ p j₀ := (Finset.mem_filter.mp hj).2
        exact ((Nat.coprime_primes (hp j) (hp j₀)).mpr hne_p).pow _ _
      have : NeZero (p j₀ ^ e j₀) := ⟨(pow_pos (hp j₀).pos _).ne'⟩
      let u := ZMod.unitOfCoprime M hcop
      let c : ℕ := (u⁻¹ : (ZMod (p j₀ ^ e j₀))ˣ).1.val
      have hcM : ((c * M : ℕ) : ZMod (p j₀ ^ e j₀)) = 1 := by
        calc
          ((c * M : ℕ) : ZMod (p j₀ ^ e j₀))
              = (u⁻¹ : (ZMod (p j₀ ^ e j₀))ˣ).1 * (u : ZMod (p j₀ ^ e j₀)) := by
            simp [c, u, ZMod.coe_unitOfCoprime, Nat.cast_mul]
          _ = 1 := Units.inv_mul u
      have hpow_eq : g (enum_p j₀) ^ (c * M) =
          fun j : I ↦ Multiplicative.ofAdd (if j = j₀ then (1 : ZMod (p j ^ e j)) else 0) := by
        ext j
        change ((c * M : ℕ) •
          (if enum_p j = enum_p j₀ then (1 : ZMod (p j ^ e j)) else 0)) =
          if j = j₀ then 1 else 0
        by_cases hj : j = j₀
        · subst hj
          simp [nsmul_eq_mul, hcM]
        · simp only [hj, ↓reduceIte]
          by_cases henum : enum_p j = enum_p j₀
          · have hne_p : p j ≠ p j₀ := fun hpj ↦ hj (henum_inj j j₀ hpj henum)
            have hj_mem : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_p⟩
            have hdvd : p j ^ e j ∣ M := Finset.dvd_prod_of_mem _ hj_mem
            have hM0 : (M : ZMod (p j ^ e j)) = 0 := (ZMod.natCast_eq_zero_iff M _).mpr hdvd
            simp [henum, nsmul_eq_mul, hM0]
          · simp [henum]
      rw [← hpow_eq]
      exact Subgroup.pow_mem _
        (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ _))) _
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hxprod : x = ∏ j₀ : I,
        (fun j : I ↦ Multiplicative.ofAdd (if j = j₀ then (1 : ZMod (p j ^ e j)) else 0)) ^
          (Multiplicative.toAdd (x j₀)).val := by
      ext j
      rw [Finset.prod_apply]
      change x j = ∏ j₀ : I, Multiplicative.ofAdd
        ((Multiplicative.toAdd (x j₀)).val • (if j = j₀ then (1 : ZMod (p j ^ e j)) else 0))
      rw [← ofAdd_sum, Finset.sum_eq_single j]
      · have : NeZero (p j ^ e j) := ⟨(pow_pos (hp j).pos _).ne'⟩
        simp only [↓reduceIte, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      · intro j₀ _ hj₀
        simp [hj₀.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hxprod]
    exact Subgroup.prod_mem _ fun j₀ _ ↦ Subgroup.pow_mem _ (hsingle j₀) _
  exact (Group.rank_le hS).trans
    (Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fin]; rfl))

private theorem rank_le_prime_pow_rank_of_equiv_directSum {A : Type*} [CommGroup A] [Finite A]
    (hne : ¬ Subsingleton A) :
    ∃ q : ℕ, q.Prime ∧ q ^ Group.rank A ≤ Nat.card (omegaSubgroup A q) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  let I := {i : ι // 0 < e i}
  have hI_nonempty : Nonempty I := by
    by_contra hI_empty
    rw [not_nonempty_iff] at hI_empty
    apply hne
    have hsub : Subsingleton (DirectSum ι fun i ↦ ZMod (p i ^ e i)) := by
      refine ⟨fun x y ↦ DFinsupp.ext fun i ↦ ?_⟩
      have hei : e i = 0 := Nat.eq_zero_of_not_pos fun hpos ↦ hI_empty.false ⟨i, hpos⟩
      have : Subsingleton (ZMod (p i ^ e i)) := by rw [hei, pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    exact Additive.ofMul.subsingleton_congr.mp (eA.toEquiv.subsingleton_congr.mpr hsub)
  let eDrop : (∀ i : ι, ZMod (p i ^ e i)) ≃+ ∀ i : I, ZMod (p i.1 ^ e i.1) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g i ↦ if h : 0 < e i then g ⟨i, h⟩ else 0
      left_inv := fun f ↦ funext fun i ↦ by
        dsimp only
        split_ifs with hi
        · rfl
        · have hei : e i = 0 := Nat.eq_zero_of_not_pos hi
          have : Subsingleton (ZMod (p i ^ e i)) := by rw [hei, pow_zero]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun g ↦ funext fun i ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd i.2 h
      map_add' := fun _ _ ↦ rfl }
  let eProd : (DirectSum ι fun i ↦ ZMod (p i ^ e i)) ≃+ ∀ i : I, ZMod (p i.1 ^ e i.1) :=
    (DirectSum.addEquivProd _).trans eDrop
  let eM : A ≃* ∀ i : I, Multiplicative (ZMod (p i.1 ^ e i.1)) :=
    MulEquiv.toAdditive.symm
      ((eA.trans eProd).trans
        (MulEquiv.piMultiplicative fun i : I ↦ ZMod (p i.1 ^ e i.1)).toAdditiveRight)
  let P : Finset ℕ := (Finset.univ : Finset I).image fun i ↦ p i.1
  have hP_ne : P.Nonempty := by
    obtain ⟨i₀⟩ := hI_nonempty
    exact ⟨p i₀.1, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
  let bucket (q : ℕ) : Finset I := Finset.univ.filter fun i : I ↦ p i.1 = q
  let r : ℕ := P.sup fun q ↦ (bucket q).card
  obtain ⟨q₀, hq₀P, hq₀_eq⟩ := Finset.exists_mem_eq_sup P hP_ne fun q ↦ (bucket q).card
  obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hq₀P
  have hq₀ : (p i₀.1).Prime := hp i₀.1
  have : Finite (∀ i : I, Multiplicative (ZMod (p i.1 ^ e i.1))) :=
    Finite.of_equiv A eM.toEquiv
  have : Group.FG (∀ i : I, Multiplicative (ZMod (p i.1 ^ e i.1))) := Monoid.fg_of_finite
  have hrank_le : Group.rank A ≤ r := by
    rw [Group.rank_congr eM]
    exact rank_pi_multiplicative_primePow_le (fun i : I ↦ p i.1) (fun i : I ↦ e i.1)
      (fun i ↦ hp i.1)
  have hcard_omega : Nat.card (omegaSubgroup A (p i₀.1)) = (p i₀.1) ^ r := by
    rw [Nat.card_congr ((omegaSubgroupEquiv eM (p i₀.1)).trans (omegaSubgroupPiEquiv _ _)).toEquiv,
      Nat.card_pi]
    have hfactor : ∀ i : I,
        Nat.card (omegaSubgroup (Multiplicative (ZMod (p i.1 ^ e i.1))) (p i₀.1)) =
          if i ∈ bucket (p i₀.1) then p i₀.1 else 1 := fun i ↦ by
      have : NeZero (p i.1 ^ e i.1) := ⟨(pow_pos (hp i.1).pos _).ne'⟩
      rw [omegaSubgroup_eq_powMonoidHom_ker, IsCyclic.card_powMonoidHom_ker,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      split_ifs with hi
      · have hp_eq : p i.1 = p i₀.1 := (Finset.mem_filter.mp hi).2
        rw [hp_eq]
        exact Nat.gcd_eq_right (dvd_pow_self _ i.2.ne')
      · have hp_ne : p i.1 ≠ p i₀.1 := fun heq ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact ((Nat.coprime_primes (hp i.1) hq₀).mpr hp_ne).pow_left (e i.1)
    calc
      ∏ i : I, Nat.card (omegaSubgroup (Multiplicative (ZMod (p i.1 ^ e i.1))) (p i₀.1))
          = ∏ i : I, if i ∈ bucket (p i₀.1) then p i₀.1 else 1 :=
        Finset.prod_congr rfl fun i _ ↦ hfactor i
      _ = ∏ _i ∈ bucket (p i₀.1), p i₀.1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
      _ = (p i₀.1) ^ (bucket (p i₀.1)).card := Finset.prod_const _
      _ = (p i₀.1) ^ r := by
        change (p i₀.1) ^ (bucket (p i₀.1)).card = (p i₀.1) ^ (P.sup fun q ↦ (bucket q).card)
        rw [hq₀_eq]
  refine ⟨p i₀.1, hq₀, ?_⟩
  rw [hcard_omega]
  exact Nat.pow_le_pow_right hq₀.pos hrank_le

/-- If every nontrivial subgroup `M ≤ A` of a finite commutative group `A` meets `B` nontrivially
(`B ⊓ M ≠ ⊥`), then `Group.rank A ≤ Group.rank B`. -/
theorem rank_le_of_forall_inf_ne_bot {A : Type*} [CommGroup A] [Finite A] {B : Subgroup A}
    (h : ∀ M : Subgroup A, M ≠ ⊥ → B ⊓ M ≠ ⊥) :
    Group.rank A ≤ Group.rank B := by
  by_cases hA : Subsingleton A
  · simp [Group.rank_eq_zero A]
  · obtain ⟨q, hq, hq_card⟩ := rank_le_prime_pow_rank_of_equiv_directSum hA
    have hVB : omegaSubgroup A q ≤ B := by
      intro a ha
      by_contra haB
      have ha_ne : a ≠ 1 := fun h1 ↦ haB (h1 ▸ B.one_mem)
      let M := Subgroup.zpowers a
      have hM_ne : M ≠ ⊥ := fun hbot ↦
        ha_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers a))
      obtain ⟨⟨b, hb_inf⟩, hb_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (h M hM_ne)
      obtain ⟨hbB, hbM⟩ := hb_inf
      have hb_ne_one : b ≠ 1 := fun h1 ↦ hb_ne (Subtype.ext h1)
      have : Fact q.Prime := ⟨hq⟩
      have hord : orderOf a = q := orderOf_eq_prime (mem_omegaSubgroup_iff.mp ha) ha_ne
      have hcardM : Nat.card M = q := by rw [Nat.card_zpowers, hord]
      have hzb : Subgroup.zpowers b ≤ M := Subgroup.zpowers_le.mpr hbM
      have hzb_ne : Subgroup.zpowers b ≠ ⊥ := fun hbot ↦
        hb_ne_one (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers b))
      have hzb_gt : 1 < Nat.card (Subgroup.zpowers b) :=
        (Subgroup.one_lt_card_iff_ne_bot _).mpr hzb_ne
      have hzb_dvd : Nat.card (Subgroup.zpowers b) ∣ q :=
        hcardM ▸ Subgroup.card_dvd_of_le hzb
      have hzb_eq_card : Nat.card (Subgroup.zpowers b) = Nat.card M := by
        rw [hcardM]
        exact (hq.eq_one_or_self_of_dvd _ hzb_dvd).resolve_left hzb_gt.ne'
      have hzb_eq : Subgroup.zpowers b = M :=
        Subgroup.eq_of_le_of_card_ge hzb hzb_eq_card.ge
      exact haB (Subgroup.zpowers_le.mpr hbB (hzb_eq ▸ Subgroup.mem_zpowers a))
    have hinj : Function.Injective (fun x : omegaSubgroup A q ↦
        (⟨⟨x.1, hVB x.2⟩, mem_omegaSubgroup_iff.mpr (Subtype.ext (mem_omegaSubgroup_iff.mp x.2))⟩ :
          omegaSubgroup B q)) := fun x y hxy ↦
      Subtype.ext (congrArg (fun z : omegaSubgroup B q ↦ (z.1 : A)) hxy)
    have hcard_le : Nat.card (omegaSubgroup A q) ≤ Nat.card (omegaSubgroup B q) :=
      Nat.card_le_card_of_injective _ hinj
    have hB_bound : Nat.card (omegaSubgroup B q) ≤ q ^ Group.rank B :=
      natCard_omegaSubgroup_prime_le_pow_rank hq
    exact (Nat.pow_le_pow_iff_right hq.one_lt).mp (hq_card.trans (hcard_le.trans hB_bound))

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

/-- Non-abelian integral witness: `Equiv.Perm (Fin 5)` is an integral of
`alternatingGroup (Fin 5)`. -/
theorem isIntegralOf_perm_fin_five :
    IsIntegralOf (Equiv.Perm (Fin 5)) (alternatingGroup (Fin 5)) :=
  ⟨MulEquiv.subgroupCongr (alternatingGroup.commutator_perm_eq (by simp))⟩

/-- `alternatingGroup (Fin 5)` is integrable (and non-abelian). -/
theorem isIntegrable_alternatingGroup_fin_five :
    IsIntegrable (alternatingGroup (Fin 5)) :=
  isIntegralOf_perm_fin_five.isIntegrable

/-- `{ofAdd 2, ofAdd 3}` is a minimal generating set of `Multiplicative (ZMod 6)` of size `2`. -/
theorem isMinimalGeneratingSet_zmod_six_two_three :
    IsMinimalGeneratingSet
      ({Multiplicative.ofAdd (2 : ZMod 6), Multiplicative.ofAdd (3 : ZMod 6)} :
        Finset (Multiplicative (ZMod 6))) := by
  let S : Finset (Multiplicative (ZMod 6)) :=
    {Multiplicative.ofAdd (2 : ZMod 6), Multiplicative.ofAdd (3 : ZMod 6)}
  change IsMinimalGeneratingSet S
  refine isMinimalGeneratingSet_iff.mpr ⟨?_, ?_⟩
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    have h2 : Multiplicative.ofAdd (2 : ZMod 6) ∈ Subgroup.closure (S : Set _) :=
      Subgroup.subset_closure (by simp [S])
    have h3 : Multiplicative.ofAdd (3 : ZMod 6) ∈ Subgroup.closure (S : Set _) :=
      Subgroup.subset_closure (by simp [S])
    have h1 : Multiplicative.ofAdd (1 : ZMod 6) ∈ Subgroup.closure (S : Set _) := by
      have hmul := Subgroup.mul_mem _ h3 (Subgroup.inv_mem _ h2)
      have h32 : Multiplicative.ofAdd (3 : ZMod 6) * (Multiplicative.ofAdd (2 : ZMod 6))⁻¹ =
          Multiplicative.ofAdd (1 : ZMod 6) := by decide
      rwa [h32] at hmul
    have hx : x = Multiplicative.ofAdd (1 : ZMod 6) ^ x.toAdd.val := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hx]
    exact Subgroup.pow_mem _ h1 x.toAdd.val
  · intro g hg htop
    have hnot_gen : ∀ a b : ZMod 6, a ≠ 0 → a * b = 0 →
        Subgroup.closure ({Multiplicative.ofAdd b} : Set (Multiplicative (ZMod 6))) ≠ ⊤ := by
      intro a b ha hab htop_b
      have hmem :
          Multiplicative.ofAdd (1 : ZMod 6) ∈ Subgroup.zpowers (Multiplicative.ofAdd b) := by
        rw [← Subgroup.zpowers_eq_closure] at htop_b
        rw [htop_b]
        trivial
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have h0 : (k : ZMod 6) * b = 1 := by
        simpa [← ofAdd_zsmul, zsmul_eq_mul] using hk
      have ha_mul : a * ((k : ZMod 6) * b) = a * 1 := congrArg (a * ·) h0
      have hzero : a = 0 := by
        calc
          a = a * 1 := (mul_one a).symm
          _ = a * ((k : ZMod 6) * b) := ha_mul.symm
          _ = (k : ZMod 6) * (a * b) := by ring
          _ = (k : ZMod 6) * 0 := by rw [hab]
          _ = 0 := mul_zero _
      exact ha hzero
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · have hs : ((S : Set (Multiplicative (ZMod 6))) \ {Multiplicative.ofAdd (2 : ZMod 6)}) =
          {Multiplicative.ofAdd (3 : ZMod 6)} := by
        ext y
        simp only [S, Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨?_, fun hy ↦ ⟨.inr hy, fun h23 ↦ ?_⟩⟩
        · rintro ⟨rfl | rfl, hne⟩
          · exact absurd rfl hne
          · rfl
        · rw [hy] at h23
          exact absurd h23 (by decide)
      exact hnot_gen 2 3 (by decide) (by decide) (hs ▸ htop)
    · rw [Finset.mem_singleton] at hg'
      subst hg'
      have hs : ((S : Set (Multiplicative (ZMod 6))) \ {Multiplicative.ofAdd (3 : ZMod 6)}) =
          {Multiplicative.ofAdd (2 : ZMod 6)} := by
        ext y
        simp only [S, Set.mem_sdiff, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        refine ⟨?_, fun hy ↦ ⟨.inl hy, fun h23 ↦ ?_⟩⟩
        · rintro ⟨rfl | rfl, hne⟩
          · rfl
          · exact absurd rfl hne
        · rw [hy] at h23
          exact absurd h23 (by decide)
      exact hnot_gen 3 2 (by decide) (by decide) (hs ▸ htop)

/-- Witness that `Group.rank < maxIrredGenCard` can be strict: `Multiplicative (ZMod 6)` is
cyclic of rank `1`, while `maxIrredGenCard ≥ 2`. -/
theorem rank_lt_maxIrredGenCard_zmod_six :
    Group.rank (Multiplicative (ZMod 6)) < maxIrredGenCard (Multiplicative (ZMod 6)) := by
  have hrank : Group.rank (Multiplicative (ZMod 6)) ≤ 1 := by
    let S₁ : Finset (Multiplicative (ZMod 6)) := {Multiplicative.ofAdd (1 : ZMod 6)}
    have hS₁ : Subgroup.closure (S₁ : Set (Multiplicative (ZMod 6))) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x = Multiplicative.ofAdd (1 : ZMod 6) ^ x.toAdd.val := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      rw [hx]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (Finset.mem_singleton_self _)) _
    exact (Group.rank_le hS₁).trans (Finset.card_singleton _).le
  have hmu : 2 ≤ maxIrredGenCard (Multiplicative (ZMod 6)) := by
    have hcard : ({Multiplicative.ofAdd (2 : ZMod 6),
        Multiplicative.ofAdd (3 : ZMod 6)} : Finset (Multiplicative (ZMod 6))).card = 2 :=
      Finset.card_pair (by decide)
    exact hcard ▸ isMinimalGeneratingSet_zmod_six_two_three.card_le_maxIrredGenCard
  omega

/-- On `Multiplicative (ZMod 4)`, `omegaSubgroup _ 2` has cardinality `2` (a nontrivial proper
subgroup). -/
theorem natCard_omegaSubgroup_zmod_four_two :
    Nat.card (omegaSubgroup (Multiplicative (ZMod 4)) 2) = 2 := by
  rw [omegaSubgroup_eq_powMonoidHom_ker, IsCyclic.card_powMonoidHom_ker,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  decide

/-- Sharpness witness for `Papers.arxiv_2602_18829.natCard_le_exponent_pow_rank`: on
`ZMod 2 × ZMod 2` (written multiplicatively),
`Nat.card = 4 = 2 ^ 2 = Monoid.exponent ^ Group.rank`. -/
theorem natCard_klein_four_eq_exponent_pow_rank :
    Nat.card (Multiplicative (ZMod 2 × ZMod 2)) =
      Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) ^
        Group.rank (Multiplicative (ZMod 2 × ZMod 2)) := by
  have h20 : (2 : ZMod 2) = 0 := by decide
  have hexp : Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
      change Multiplicative.ofAdd ((2 : ℕ) • x.toAdd) = 1
      have : (2 : ℕ) • x.toAdd = 0 := by
        ext <;> simp [nsmul_eq_mul, h20]
      rw [this, ofAdd_zero]
    · have hx : orderOf (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) = 2 := by
        refine orderOf_eq_prime ?_ (by decide)
        change Multiplicative.ofAdd ((2 : ℕ) • ((1 : ZMod 2), (0 : ZMod 2))) = 1
        have : (2 : ℕ) • ((1 : ZMod 2), (0 : ZMod 2)) = 0 := by
          ext <;> simp [nsmul_eq_mul, h20]
        rw [this, ofAdd_zero]
      calc
        2 = orderOf (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) := hx.symm
        _ ∣ Monoid.exponent (Multiplicative (ZMod 2 × ZMod 2)) :=
          Monoid.order_dvd_exponent (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hrank : Group.rank (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
    have hle : Group.rank (Multiplicative (ZMod 2 × ZMod 2)) ≤ 2 := by
      let S : Finset (Multiplicative (ZMod 2 × ZMod 2)) :=
        {Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)),
         Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))}
      have hS : Subgroup.closure (S : Set (Multiplicative (ZMod 2 × ZMod 2))) = ⊤ := by
        refine eq_top_iff.mpr fun x _ ↦ ?_
        let a := x.toAdd.1
        let b := x.toAdd.2
        have ha : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))) ^ a.val ∈
            Subgroup.closure (S : Set (Multiplicative (ZMod 2 × ZMod 2))) :=
          Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [S])) _
        have hb : (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) ^ b.val ∈
            Subgroup.closure (S : Set (Multiplicative (ZMod 2 × ZMod 2))) :=
          Subgroup.pow_mem _ (Subgroup.subset_closure (by simp [S])) _
        have hmul := Subgroup.mul_mem _ ha hb
        have hpair : Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)) ^ a.val *
            Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2)) ^ b.val = x := by
          change Multiplicative.ofAdd
            (a.val • ((1 : ZMod 2), (0 : ZMod 2)) + b.val • ((0 : ZMod 2), (1 : ZMod 2))) = x
          apply Multiplicative.toAdd.injective
          ext <;> simp [a, b, nsmul_eq_mul]
        exact hpair ▸ hmul
      exact (Group.rank_le hS).trans Finset.card_le_two
    have hge : 2 ≤ Group.rank (Multiplicative (ZMod 2 × ZMod 2)) := by
      have hbound := natCard_le_exponent_pow_rank (A := Multiplicative (ZMod 2 × ZMod 2))
      rw [hcard, hexp] at hbound
      by_contra hlt
      have h1 : Group.rank (Multiplicative (ZMod 2 × ZMod 2)) ≤ 1 := by omega
      have hpow : 2 ^ Group.rank (Multiplicative (ZMod 2 × ZMod 2)) ≤ 2 ^ 1 :=
        Nat.pow_le_pow_right (by decide) h1
      omega
    omega
  rw [hcard, hexp, hrank]
  decide

end Papers.arxiv_2602_18829
