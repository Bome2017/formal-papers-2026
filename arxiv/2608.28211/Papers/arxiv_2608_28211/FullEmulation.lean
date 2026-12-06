module

/-
Source paper attribution (adapted work):
Adapted from S. Bardyla, L. Elliott, and Y. Péresse, "Maximal subgroups of homeomorphism groups",
arXiv:2608.28211 (v1), https://arxiv.org/abs/2608.28211. Copyright © 2026 S. Bardyla, L. Elliott,
and Y. Péresse, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (subject to the Section 5 disclaimer of
warranties: provided without warranties of any kind). This file is an AI-generated Lean 4
adaptation of the source preprint and does not imply endorsement by the authors or licensor.
-/

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.Algebra.ConstMulAction
public import Papers.arxiv_2608_28211.Homeoclastic
import PaperLib.Topology.Homeomorph.Gluing
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
/-!
# Full Emulation of Homeomorphism Groups and Maximal Subgroups via TM Ultrafilters

This module formalizes full group actions, emulation and full emulation of homeomorphism groups,
supported subgroups on subsets and topological moieties, the induced group action on topological
moiety ultrafilters, the maximality and distinctness of topological moiety ultrafilter stabilizers,
and the main cardinal bounds on maximal subgroups from Sections 2, 3, and 4 of S. Bardyla,
L. Elliott, and Y. Péresse, *Maximal subgroups of homeomorphism groups* (`arXiv:2608.28211v1`),
proved under standard Lean axioms.

## Main declarations

- **Action homomorphism, full actions, and emulation**:
  - `MulAction.toHomeomorphHom`, `MulAction.toHomeomorphHom_apply`,
    `MulAction.mem_ker_toHomeomorphHom_iff`.
  - `MulAction.ActsFully`, `MulAction.actsFully_def`, `Homeomorph.actsFully_self`.
  - `MulAction.EmulatesHomeo`, `MulAction.emulatesHomeo_def`, `MulAction.emulatesHomeo_iff_fin`,
    `MulAction.EmulatesHomeo.exists_image_smul_eq`, `Homeomorph.emulatesHomeo_self`.
  - `MulAction.FullyEmulatesHomeo`, `MulAction.fullyEmulatesHomeo_def`,
    `MulAction.FullyEmulatesHomeo.emulatesHomeo`, `MulAction.FullyEmulatesHomeo.actsFully`,
    `Homeomorph.fullyEmulatesHomeo_self`.
- **Action supports and supported subgroups**:
  - `MulAction.actionSupport`, `MulAction.actionSupport_def`, `MulAction.mem_actionSupport_iff`.
  - `MulAction.supportedSubgroup`, `MulAction.supportedSubgroup_def`,
    `MulAction.mem_supportedSubgroup_iff`,
    `MulAction.mem_supportedSubgroup_iff_actionSupport_subset`,
    `MulAction.supportedSubgroup_mono`, `MulAction.supportedSubgroup_map_conj`,
    `MulAction.supportedSubgroup_conj`.
  - `MulAction.instMulActionSupportedSubgroup`,
    `MulAction.instContinuousConstSMulSupportedSubgroup`,
    `MulAction.FullyEmulatesHomeo.supportedSubgroup`,
    `MulAction.FullyEmulatesHomeo.supportedSubgroup_of_isKappaHomeoclastic`,
    `MulAction.FullyEmulatesHomeo.supportedSubgroup_sup_eq_top`.
- **Action on TM ultrafilters, stabilizer maximality, and maximal subgroup cardinality**:
  - `MulAction.instMulActionTMFilter`, `MulAction.instMulActionTMUltrafilter`,
    `MulAction.mem_smul_tmUltrafilter_iff`, `MulAction.image_smul_mem_smul_tmUltrafilter_iff`,
    `MulAction.coe_smul_tmUltrafilter`.
  - `MulAction.tmUltrafilterStabilizer`, `MulAction.mem_tmUltrafilterStabilizer_iff`,
    `MulAction.mem_tmUltrafilterStabilizer_iff_moieties`,
    `MulAction.supportedSubgroup_compl_le_tmUltrafilterStabilizer`.
  - `MulAction.FullyEmulatesHomeo.isCoatom_tmUltrafilterStabilizer`,
    `MulAction.FullyEmulatesHomeo.tmUltrafilterStabilizer_injective`.
  - `MulAction.FullyEmulatesHomeo.lift_two_pow_two_pow_le_card_maximalSubgroups`,
    `MulAction.FullyEmulatesHomeo.two_pow_two_pow_le_card_maximalSubgroups`,
    `MulAction.card_group_le_two_pow_of_isTopologicalBasis`,
    `MulAction.card_maximalSubgroups_le_two_pow_two_pow_of_isTopologicalBasis`,
    `MulAction.FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow`,
    `Homeomorph.two_pow_two_pow_le_card_maximalSubgroups`,
    `Homeomorph.card_maximalSubgroups_eq_two_pow_two_pow`.

## Source correspondence

- Section 2:
  - Action homomorphism convention (`Moieties.tex`, lines 237–240):
    `MulAction.toHomeomorphHom`, `Homeomorph.toHomeomorphHom_self`,
    `Homeomorph.ker_toHomeomorphHom_self`.
  - Definition 2.5 (`Moieties.tex`, lines 241–244):
    `MulAction.ActsFully`, `Homeomorph.actsFully_self`.
  - Definition 2.6 (`Moieties.tex`, lines 247–249):
    `MulAction.EmulatesHomeo`, `MulAction.emulatesHomeo_iff_fin`, `Homeomorph.emulatesHomeo_self`.
  - Definition 2.7 (`Moieties.tex`, lines 251–254):
    `MulAction.FullyEmulatesHomeo`, `Homeomorph.fullyEmulatesHomeo_self`.
  - Theorem 2.9 (`Moieties.tex`, lines 270–274 & 631–634):
    `MulAction.FullyEmulatesHomeo.lift_two_pow_two_pow_le_card_maximalSubgroups`,
    `MulAction.FullyEmulatesHomeo.two_pow_two_pow_le_card_maximalSubgroups`,
    `MulAction.card_group_le_two_pow_of_isTopologicalBasis`,
    `MulAction.card_maximalSubgroups_le_two_pow_two_pow_of_isTopologicalBasis`,
    `MulAction.FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow`,
    `Homeomorph.card_maximalSubgroups_eq_two_pow_two_pow`.
- Section 3:
  - Lemma 3.2 (`Moieties.tex`, lines 350–352):
    `MulAction.EmulatesHomeo.exists_image_smul_eq`.
- Section 4:
  - Definition 4.1 (`Moieties.tex`, lines 510–513):
    `MulAction.actionSupport`, `MulAction.supportedSubgroup`.
  - Proposition 4.2 (`Moieties.tex`, lines 514–531):
    `MulAction.FullyEmulatesHomeo.supportedSubgroup`,
    `MulAction.FullyEmulatesHomeo.supportedSubgroup_of_isKappaHomeoclastic`.
  - Lemma 4.3 (`Moieties.tex`, lines 538–576):
    `MulAction.FullyEmulatesHomeo.supportedSubgroup_sup_eq_top`.
  - Lemma 4.4 (`Moieties.tex`, lines 578–590):
    `MulAction.instMulActionTMFilter`, `MulAction.instMulActionTMUltrafilter`,
    `MulAction.coe_smul_tmUltrafilter`.
  - Definition 4.5 and Equation (1) (`Moieties.tex`, lines 592–610):
    `MulAction.tmUltrafilterStabilizer`, `MulAction.mem_tmUltrafilterStabilizer_iff_moieties`,
    `MulAction.supportedSubgroup_compl_le_tmUltrafilterStabilizer`.
  - Theorem 4.6 (`Moieties.tex`, lines 596–627):
    `MulAction.FullyEmulatesHomeo.isCoatom_tmUltrafilterStabilizer`,
    `MulAction.FullyEmulatesHomeo.tmUltrafilterStabilizer_injective`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal Filter Topology
open Function Set

universe u v

namespace Papers.arxiv_2608_28211

open Papers.arxiv_2608_28211.TopologicalSpace
open _root_.TopologicalSpace (IsTopologicalBasis)

/-! ### Private topological and moiety helpers -/

section PrivateHelpers

private noncomputable def extendClopenHomeomorph {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) (f : U ≃ₜ U) : X ≃ₜ X :=
  hU.isOpen.isOpenEmbedding_subtypeVal.extendHomeomorph f hU.isClosed
    Subtype.range_coe.symm.subset fun z hz ↦ (hz z.2).elim

private lemma extendClopenHomeomorph_apply_coe {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) (f : U ≃ₜ U) (x : U) : extendClopenHomeomorph hU f x = f x :=
  hU.isOpen.isOpenEmbedding_subtypeVal.extendHomeomorph_apply_image f hU.isClosed
    Subtype.range_coe.symm.subset (fun z hz ↦ (hz z.2).elim) x

private lemma extendClopenHomeomorph_apply_of_notMem {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsClopen U) (f : U ≃ₜ U) {x : X} (hx : x ∉ U) : extendClopenHomeomorph hU f x = x :=
  hU.isOpen.isOpenEmbedding_subtypeVal.extendHomeomorph_apply_of_notMem f hU.isClosed
    Subtype.range_coe.symm.subset (fun z hz ↦ (hz z.2).elim) hx

private noncomputable def restrictSmulHomeomorph {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (g : G) {U : Set X}
    (hU : (g • ·) '' U = U) : U ≃ₜ U :=
  (_root_.Homeomorph.smul g).sets (((_root_.Homeomorph.smul g).preimage_image U).symm.trans
    (congrArg ((_root_.Homeomorph.smul g) ⁻¹' ·) hU))

private lemma image_smul_compl {G : Type v} {X : Type u} [Group G] [MulAction G X]
    (g : G) (U : Set X) : (g • ·) '' Uᶜ = ((g • ·) '' U)ᶜ :=
  (_root_.MulAction.toPerm g).image_compl U

private lemma preimage_smul_eq_image_inv_smul {G : Type v} {X : Type u} [Group G] [MulAction G X]
    (g : G) (U : Set X) :
    (g • ·) ⁻¹' U = (g⁻¹ • ·) '' U := by
  ext x
  refine ⟨fun hx ↦ ⟨g • x, hx, inv_smul_smul g x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  simpa only [mem_preimage, smul_inv_smul] using hy

private lemma isTopologicalMoiety_preimage_of_diff_contains_moiety {X : Type u}
    [TopologicalSpace X] [IsHomeoclastic X] {U V M : Set X}
    (hUV : U ⊆ V) (hU : IsTopologicalMoiety U) (hV : IsTopologicalMoiety V)
    (hM : IsTopologicalMoiety M) (hMVU : M ⊆ V \ U) :
    IsTopologicalMoiety ((↑) ⁻¹' U : Set V) := by
  rw [isTopologicalMoiety_iff]
  have hcl : IsClopen ((↑) ⁻¹' U : Set V) := hU.isClopen.preimage continuous_subtype_val
  obtain ⟨eU⟩ := hU.nonempty_homeomorph
  obtain ⟨eV⟩ := hV.nonempty_homeomorph
  have hW_img : ((↑) '' ((↑) ⁻¹' U : Set V) : Set X) = U := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hUV]
  have eW : ↥((↑) ⁻¹' U : Set V) ≃ₜ V :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage ((↑) ⁻¹' U : Set V)).trans
      ((_root_.Homeomorph.setCongr hW_img).trans (eU.trans eV.symm))
  have hdiff_cl : IsClopen (V \ U) := hV.isClopen.diff hU.isClopen
  obtain ⟨eDiff⟩ :=
    (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hdiff_cl).mpr ⟨M, hMVU, hM⟩
  have hWc_img : ((↑) '' (((↑) ⁻¹' U : Set V)ᶜ) : Set X) = V \ U := by
    ext x
    simp only [mem_image, mem_compl_iff, mem_preimage, Subtype.exists, mem_sdiff]
    exact ⟨fun ⟨_, hxV, hxU, hEq⟩ ↦ hEq ▸ ⟨hxV, hxU⟩,
      fun ⟨hxV, hxU⟩ ↦ ⟨x, hxV, hxU, rfl⟩⟩
  have eWc : ↥(((↑) ⁻¹' U : Set V)ᶜ) ≃ₜ V :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (((↑) ⁻¹' U : Set V)ᶜ)).trans
      ((_root_.Homeomorph.setCongr hWc_img).trans (eDiff.trans eV.symm))
  exact ⟨hcl, ⟨eW⟩, ⟨eWc⟩⟩

private lemma exists_moiety_partition_two {X : Type u} [TopologicalSpace X] [IsHomeoclastic X]
    {U : Set X} (hU : IsTopologicalMoiety U) :
    ∃ U₁ U₂ : Set X, Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = U ∧
      IsTopologicalMoiety U₁ ∧ IsTopologicalMoiety U₂ := by
  have hUclast : IsHomeoclastic U := hU.isHomeoclastic
  obtain ⟨M, hM⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := U)
  refine ⟨(↑) '' M, (↑) '' Mᶜ, ?_, ?_, hU.image_val hM, hU.image_val hM.compl⟩
  · rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_image, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact hb (Subtype.ext hab ▸ ha)
  · classical
    ext x
    refine ⟨by rintro (⟨a, _, rfl⟩ | ⟨a, _, rfl⟩) <;> exact a.2, fun hx ↦
      if hxM : (⟨x, hx⟩ : U) ∈ M then Or.inl ⟨⟨x, hx⟩, hxM, rfl⟩
      else Or.inr ⟨⟨x, hx⟩, hxM, rfl⟩⟩

end PrivateHelpers

/-! ### 1. Action Homomorphism, Full Actions, and Emulation -/
namespace MulAction
section ActionDefs
/-- Every subgroup of a group acting continuously by homeomorphisms on `X` inherits a continuous
action in the spatial argument. -/
scoped instance instContinuousConstSMulSubgroup {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (H : Subgroup G) :
    ContinuousConstSMul H X where
  continuous_const_smul h := continuous_const_smul (h : G)

/-- The group homomorphism `G →* (X ≃ₜ X)` sending each `g : G` to `Homeomorph.smul g`. -/
@[expose]
def toHomeomorphHom (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : G →* (X ≃ₜ X) where
  toFun := _root_.Homeomorph.smul
  map_one' := _root_.Homeomorph.ext <| one_smul G
  map_mul' g₁ g₂ := _root_.Homeomorph.ext <| mul_smul g₁ g₂

/-- Applying `MulAction.toHomeomorphHom G X` to `g` yields `Homeomorph.smul g`. -/
@[simp, grind =]
theorem toHomeomorphHom_apply {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) :
    toHomeomorphHom G X g = _root_.Homeomorph.smul g := rfl

/-- An element `g : G` lies in the kernel of `MulAction.toHomeomorphHom G X` if and only if `g`
fixes every point of `X`. -/
theorem mem_ker_toHomeomorphHom_iff {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {g : G} :
    g ∈ (toHomeomorphHom G X).ker ↔ ∀ x : X, g • x = x := by
  rw [MonoidHom.mem_ker, _root_.Homeomorph.ext_iff]; rfl

/-- A group `G` acting by homeomorphisms on a topological space `X` acts fully on `X` if every
self-homeomorphism `h : X ≃ₜ X` that locally agrees with elements of `G` on an open cover of `X`
is induced globally by some element of `G`. -/
@[expose] def ActsFully (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  ∀ h : X ≃ₜ X, (∃ C : Set (Set X), (∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ ∧
    ∀ U ∈ C, ∃ g : G, Set.EqOn (toHomeomorphHom G X g) h U) →
      ∃ g : G, ∀ x : X, toHomeomorphHom G X g x = h x

/-- Definitional unfolding of `MulAction.ActsFully`. -/
theorem actsFully_def (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    ActsFully G X ↔
      ∀ h : X ≃ₜ X, (∃ C : Set (Set X), (∀ U ∈ C, IsOpen U) ∧ ⋃₀ C = Set.univ ∧
        ∀ U ∈ C, ∃ g : G, Set.EqOn (g • ·) h U) → ∃ g : G, ∀ x : X, g • x = h x := Iff.rfl

/-- A group `G` acting by homeomorphisms on a topological space `X` emulates `X ≃ₜ X` if for every
pair of finite partitions `P` and `Q` of `X` into equal numbers of topological moieties and every
bijection `φ : ↥P ≃ ↥Q`, some element `g : G` maps `A.1` onto `(φ A).1` for every `A : ↥P`. -/
@[expose] def EmulatesHomeo (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  ∀ (P Q : Set (Set X)), Setoid.IsPartition P → Setoid.IsPartition Q →
    P.Finite → Q.Finite → #P = #Q →
    (∀ A ∈ P, TopologicalSpace.IsTopologicalMoiety A) →
    (∀ B ∈ Q, TopologicalSpace.IsTopologicalMoiety B) →
    ∀ φ : ↥P ≃ ↥Q, ∃ g : G, ∀ A : ↥P, (toHomeomorphHom G X g) '' A.1 = (φ A).1

/-- Definitional unfolding of `MulAction.EmulatesHomeo`. -/
theorem emulatesHomeo_def (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    EmulatesHomeo G X ↔
      ∀ (P Q : Set (Set X)), Setoid.IsPartition P → Setoid.IsPartition Q →
        P.Finite → Q.Finite → #P = #Q →
        (∀ A ∈ P, TopologicalSpace.IsTopologicalMoiety A) →
        (∀ B ∈ Q, TopologicalSpace.IsTopologicalMoiety B) →
        ∀ φ : ↥P ≃ ↥Q, ∃ g : G, ∀ A : ↥P, (g • ·) '' A.1 = (φ A).1 := Iff.rfl

/-- Indexed finite-tuple characterization of `MulAction.EmulatesHomeo`: `G` emulates `X ≃ₜ X` if
and only if for every `n : ℕ` and every pair of `Fin n`-indexed pairwise disjoint covers `P` and
`Q` of `X` by topological moieties, some `g : G` maps `P i` onto `Q i` for all `i : Fin n`. -/
theorem emulatesHomeo_iff_fin {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    EmulatesHomeo G X ↔
      ∀ (n : ℕ) (P Q : Fin n → Set X),
        Pairwise (Disjoint on P) → Pairwise (Disjoint on Q) →
        (⋃ i, P i) = Set.univ → (⋃ i, Q i) = Set.univ →
        (∀ i, IsTopologicalMoiety (P i)) → (∀ i, IsTopologicalMoiety (Q i)) →
        ∃ g : G, ∀ i : Fin n, (g • ·) '' P i = Q i := by
  refine ⟨fun hG n P Q hPdj hQdj hPcov hQcov hPM hQM ↦ ?_,
    fun hfin P Q hP hQ hPfin hQfin _ hPM hQM φ ↦ ?_⟩
  · by_cases hneX : Nonempty X
    · have hPinj : Injective P := fun i j hij ↦ by
        by_contra hne
        exact (hPM i).ne_empty_of_nonempty ((hPdj hne).eq_bot_of_le hij.le)
      have hQinj : Injective Q := fun i j hij ↦ by
        by_contra hne
        exact (hQM i).ne_empty_of_nonempty ((hQdj hne).eq_bot_of_le hij.le)
      have hPpart : Setoid.IsPartition (range P) := by
        refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
          exact hPdj fun hij ↦ hne (congrArg P hij)
        · intro x
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hPcov ▸ mem_univ x)
          exact ⟨P i, ⟨i, rfl⟩, hi⟩
        · rintro ⟨i, hi⟩
          exact (hPM i).ne_empty_of_nonempty hi
      have hQpart : Setoid.IsPartition (range Q) := by
        refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
        · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
          exact hQdj fun hij ↦ hne (congrArg Q hij)
        · intro x
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hQcov ▸ mem_univ x)
          exact ⟨Q i, ⟨i, rfl⟩, hi⟩
        · rintro ⟨i, hi⟩
          exact (hQM i).ne_empty_of_nonempty hi
      let eP : Fin n ≃ ↥(range P) := Equiv.ofInjective P hPinj
      let eQ : Fin n ≃ ↥(range Q) := Equiv.ofInjective Q hQinj
      let φ : ↥(range P) ≃ ↥(range Q) := eP.symm.trans eQ
      have hcard : #(range P) = #(range Q) := Cardinal.mk_congr φ
      obtain ⟨g, hg⟩ := hG (range P) (range Q) hPpart hQpart (finite_range P) (finite_range Q)
        hcard (by rintro _ ⟨i, rfl⟩; exact hPM i) (by rintro _ ⟨i, rfl⟩; exact hQM i) φ
      refine ⟨g, fun i ↦ ?_⟩
      simpa [φ, eP, eQ] using hg (eP i)
    · have hemp : IsEmpty X := not_nonempty_iff.mp hneX
      refine ⟨1, fun i ↦ ?_⟩
      rw [eq_empty_of_isEmpty (P i), eq_empty_of_isEmpty (Q i), image_empty]
  · classical
    have hFinP : Finite ↥P := hPfin.to_subtype
    let _ : Fintype ↥P := Fintype.ofFinite ↥P
    let n : ℕ := Fintype.card ↥P
    let eP : Fin n ≃ ↥P := (Fintype.equivFin ↥P).symm
    let P' : Fin n → Set X := fun i ↦ (eP i).1
    let Q' : Fin n → Set X := fun i ↦ (φ (eP i)).1
    have hP'dj : Pairwise (Disjoint on P') := fun i j hij ↦
      hP.pairwiseDisjoint (eP i).2 (eP j).2 fun hEq ↦ hij (eP.injective (Subtype.ext hEq))
    have hQ'dj : Pairwise (Disjoint on Q') := fun i j hij ↦
      hQ.pairwiseDisjoint (φ (eP i)).2 (φ (eP j)).2 fun hEq ↦
        hij (eP.injective (φ.injective (Subtype.ext hEq)))
    have hP'cov : (⋃ i, P' i) = Set.univ := by
      ext x
      simp only [P', mem_iUnion, mem_univ, iff_true]
      obtain ⟨A, ⟨hAP, hxA⟩, _⟩ := hP.2 x
      obtain ⟨i, hi⟩ := eP.surjective ⟨A, hAP⟩
      exact ⟨i, congrArg Subtype.val hi ▸ hxA⟩
    have hQ'cov : (⋃ i, Q' i) = Set.univ := by
      ext x
      simp only [Q', mem_iUnion, mem_univ, iff_true]
      obtain ⟨B, ⟨hBQ, hxB⟩, _⟩ := hQ.2 x
      obtain ⟨i, hi⟩ := (eP.trans φ).surjective ⟨B, hBQ⟩
      exact ⟨i, congrArg Subtype.val hi ▸ hxB⟩
    obtain ⟨g, hg⟩ := hfin n P' Q' hP'dj hQ'dj hP'cov hQ'cov
      (fun i ↦ hPM (eP i).1 (eP i).2) (fun i ↦ hQM (φ (eP i)).1 (φ (eP i)).2)
    refine ⟨g, fun A ↦ ?_⟩
    obtain ⟨i, rfl⟩ := eP.surjective A
    exact hg i

/-- If `G` emulates `X ≃ₜ X`, then `G` acts transitively on the topological moieties of `X`: for
any two topological moieties `A` and `B` of `X`, some `g : G` satisfies `(g • ·) '' A = B`. -/
theorem EmulatesHomeo.exists_image_smul_eq {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hG : EmulatesHomeo G X) {A B : Set X}
    (hA : IsTopologicalMoiety A) (hB : IsTopologicalMoiety B) :
    ∃ g : G, (g • ·) '' A = B := by
  have hdj : ∀ S : Set X, Pairwise (Disjoint on ![S, Sᶜ]) := fun S i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact (hij rfl).elim
  have hcov : ∀ S : Set X, (⋃ i : Fin 2, ![S, Sᶜ] i) = Set.univ := fun S ↦ by
    ext x
    simp [Fin.exists_fin_two, em]
  obtain ⟨g, hg⟩ := emulatesHomeo_iff_fin.mp hG 2 ![A, Aᶜ] ![B, Bᶜ]
    (hdj A) (hdj B) (hcov A) (hcov B)
    (fun i ↦ by fin_cases i <;> [exact hA; exact hA.compl])
    (fun i ↦ by fin_cases i <;> [exact hB; exact hB.compl])
  exact ⟨g, hg 0⟩

/-- A group `G` acting by homeomorphisms on a topological space `X` fully emulates `X ≃ₜ X` if `G`
emulates `X ≃ₜ X` and acts fully on `X`. -/
@[expose] def FullyEmulatesHomeo (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  EmulatesHomeo G X ∧ ActsFully G X

/-- Definitional unfolding of `MulAction.FullyEmulatesHomeo`. -/
theorem fullyEmulatesHomeo_def (G : Type v) (X : Type u) [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    FullyEmulatesHomeo G X ↔ EmulatesHomeo G X ∧ ActsFully G X := Iff.rfl

/-- Projection to `MulAction.EmulatesHomeo` from `MulAction.FullyEmulatesHomeo`. -/
theorem FullyEmulatesHomeo.emulatesHomeo {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hG : FullyEmulatesHomeo G X) :
    EmulatesHomeo G X := hG.1

/-- Projection to `MulAction.ActsFully` from `MulAction.FullyEmulatesHomeo`. -/
theorem FullyEmulatesHomeo.actsFully {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (hG : FullyEmulatesHomeo G X) :
    ActsFully G X := hG.2

end ActionDefs
end MulAction

namespace Homeomorph
/-- For the tautological action of `X ≃ₜ X` on `X`, `MulAction.toHomeomorphHom (X ≃ₜ X) X` is the
identity homomorphism. -/
@[simp]
theorem toHomeomorphHom_self (X : Type u) [TopologicalSpace X] :
    MulAction.toHomeomorphHom (X ≃ₜ X) X = MonoidHom.id (X ≃ₜ X) := by ext h x; rfl

/-- The kernel of `MulAction.toHomeomorphHom (X ≃ₜ X) X` is the trivial subgroup `⊥`. -/
theorem ker_toHomeomorphHom_self (X : Type u) [TopologicalSpace X] :
    (MulAction.toHomeomorphHom (X ≃ₜ X) X).ker = ⊥ := by
  rw [toHomeomorphHom_self, MonoidHom.ker_id]

/-- The full homeomorphism group `X ≃ₜ X` acts fully on `X`. -/
theorem actsFully_self (X : Type u) [TopologicalSpace X] :
    MulAction.ActsFully (X ≃ₜ X) X := fun h _ ↦ ⟨h, fun _ ↦ rfl⟩

/-- The full homeomorphism group `X ≃ₜ X` emulates itself on every topological space `X`. -/
theorem emulatesHomeo_self (X : Type u) [TopologicalSpace X] :
    MulAction.EmulatesHomeo (X ≃ₜ X) X := by
  rw [MulAction.emulatesHomeo_iff_fin]
  intro n P Q hPdj hQdj hPcov hQcov hPM hQM
  let e : ∀ i : Fin n, P i ≃ₜ Q i := fun i ↦
    (Classical.choice (hPM i).nonempty_homeomorph).trans
      (Classical.choice (hQM i).nonempty_homeomorph).symm
  have he : _root_.Homeomorph.IsCompatibleCoverFamily e :=
    _root_.Homeomorph.isCompatibleCoverFamily_of_pairwise_disjoint e
      (fun _ _ h ↦ hPdj h) (fun _ _ h ↦ hQdj h)
  let H : X ≃ₜ X := he.glueOpen (fun i ↦ (hPM i).isClopen.isOpen) hPcov
    (fun i ↦ (hQM i).isClopen.isOpen) hQcov
  refine ⟨H, fun i ↦ ?_⟩
  ext y
  simp only [_root_.Homeomorph.smul_def, mem_image]
  refine ⟨fun ⟨x, hxP, hxEq⟩ ↦ ?_, fun hyQ ↦ ?_⟩
  · rw [← hxEq, he.glueOpen_apply_of_mem _ hPcov _ hQcov hxP]; exact (e i ⟨x, hxP⟩).2
  · refine ⟨((e i).symm ⟨y, hyQ⟩ : X), ((e i).symm ⟨y, hyQ⟩).2, ?_⟩
    rw [he.glueOpen_apply_of_mem _ hPcov _ hQcov ((e i).symm ⟨y, hyQ⟩).2]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyQ⟩)

/-- The full homeomorphism group `X ≃ₜ X` fully emulates itself on every topological space `X`. -/
theorem fullyEmulatesHomeo_self (X : Type u) [TopologicalSpace X] :
    MulAction.FullyEmulatesHomeo (X ≃ₜ X) X := ⟨emulatesHomeo_self X, actsFully_self X⟩

end Homeomorph

/-! ### 2. Action Supports and Supported Subgroups -/

namespace MulAction
section SupportedSubgroup

/-- The support `{x : X | f • x ≠ x}` of an element `f : G` acting on `X`. -/
@[expose]
def actionSupport {G : Type v} {X : Type u} [Group G] [MulAction G X] (f : G) : Set X :=
  {x : X | f • x ≠ x}

/-- Definitional unfolding of `MulAction.actionSupport`. -/
theorem actionSupport_def {G : Type v} {X : Type u} [Group G] [MulAction G X] (f : G) :
    actionSupport f = {x : X | f • x ≠ x} := rfl

/-- Membership characterization for `MulAction.actionSupport`. -/
@[simp, grind =]
theorem mem_actionSupport_iff {G : Type v} {X : Type u} [Group G] [MulAction G X] {f : G}
    {x : X} : x ∈ actionSupport f ↔ f • x ≠ x := Iff.rfl

/-- Non-membership in `MulAction.actionSupport` characterizes fixed points of `f`. -/
theorem notMem_actionSupport_iff {G : Type v} {X : Type u} [Group G] [MulAction G X] {f : G}
    {x : X} : x ∉ actionSupport f ↔ f • x = x := not_ne_iff

/-- The subgroup `G_A` of `G` consisting of elements supported in `A`, i.e., fixing `Aᶜ`
pointwise. -/
@[expose]
def supportedSubgroup (G : Type v) {X : Type u} [Group G] [MulAction G X] (A : Set X) :
    Subgroup G := fixingSubgroup G Aᶜ

/-- Definitional unfolding of `MulAction.supportedSubgroup` as `fixingSubgroup G Aᶜ`. -/
theorem supportedSubgroup_def (G : Type v) {X : Type u} [Group G] [MulAction G X] (A : Set X) :
    supportedSubgroup G A = fixingSubgroup G Aᶜ := rfl

/-- Membership in `MulAction.supportedSubgroup G A` means fixing every point outside `A`. -/
@[simp, grind =]
theorem mem_supportedSubgroup_iff {G : Type v} {X : Type u} [Group G] [MulAction G X]
    {A : Set X} {f : G} : f ∈ supportedSubgroup G A ↔ ∀ x ∉ A, f • x = x :=
  mem_fixingSubgroup_iff G

/-- An element `f : G` belongs to `MulAction.supportedSubgroup G A` if and only if its action
support is contained in `A`. -/
theorem mem_supportedSubgroup_iff_actionSupport_subset {G : Type v} {X : Type u} [Group G]
    [MulAction G X] {A : Set X} {f : G} :
    f ∈ supportedSubgroup G A ↔ actionSupport f ⊆ A := by
  rw [mem_supportedSubgroup_iff, Set.subset_def]
  exact ⟨fun h x hx ↦ by_contra fun hxA ↦ hx (h x hxA),
    fun h x hxA ↦ by_contra fun hne ↦ hxA (h x hne)⟩

/-- `MulAction.supportedSubgroup G` is monotone with respect to set inclusion. -/
theorem supportedSubgroup_mono {G : Type v} {X : Type u} [Group G] [MulAction G X] :
    Monotone (supportedSubgroup G : Set X → Subgroup G) :=
  fun _ _ hAB ↦ fixingSubgroup_antitone G X (compl_subset_compl.mpr hAB)

/-- Conjugating `MulAction.supportedSubgroup G A` by `g : G` yields
`MulAction.supportedSubgroup G ((g • ·) '' A)`. -/
theorem supportedSubgroup_map_conj {G : Type v} {X : Type u} [Group G] [MulAction G X]
    (g : G) (A : Set X) :
    (supportedSubgroup G A).map (MulAut.conj g : G →* G) =
      supportedSubgroup G ((g • ·) '' A) := by
  ext k
  simp only [Subgroup.mem_map, mem_supportedSubgroup_iff]
  refine ⟨?_, fun hk ↦ ⟨g⁻¹ * k * g, fun y hyA ↦ ?_, ?_⟩⟩
  · rintro ⟨f, hf, rfl⟩ x hx
    have hxg : g⁻¹ • x ∉ A := fun hmem ↦ hx ⟨g⁻¹ • x, hmem, smul_inv_smul g x⟩
    change (g * f * g⁻¹) • x = x
    rw [mul_smul, mul_smul, hf (g⁻¹ • x) hxg, smul_inv_smul]
  · have hgy : g • y ∉ (g • ·) '' A :=
      fun ⟨a, ha, hag⟩ ↦ hyA (_root_.MulAction.injective g hag ▸ ha)
    rw [mul_smul, mul_smul, hk (g • y) hgy, inv_smul_smul]
  · change g * (g⁻¹ * k * g) * g⁻¹ = k
    simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

/-- If `(g • ·) '' A = B`, then conjugating `MulAction.supportedSubgroup G A` by `g` yields
`MulAction.supportedSubgroup G B`. -/
theorem supportedSubgroup_conj {G : Type v} {X : Type u} [Group G] [MulAction G X]
    {g : G} {A B : Set X} (h : (g • ·) '' A = B) :
    (supportedSubgroup G A).map (MulAut.conj g : G →* G) = supportedSubgroup G B := by
  rw [supportedSubgroup_map_conj, h]

/-- Every element of `MulAction.supportedSubgroup G U` maps `U` into `U`. -/
theorem smul_mem_of_mem_supportedSubgroup {G : Type v} {X : Type u} [Group G] [MulAction G X]
    {U : Set X} {f : G} (hf : f ∈ supportedSubgroup G U) {x : X} (hx : x ∈ U) : f • x ∈ U := by
  by_contra hfx
  have hinv : f⁻¹ ∈ supportedSubgroup G U := Subgroup.inv_mem _ hf
  have heq : f⁻¹ • (f • x) = f • x := mem_supportedSubgroup_iff.mp hinv (f • x) hfx
  rw [inv_smul_smul] at heq
  exact hfx (heq ▸ hx)

/-- Every element of `MulAction.supportedSubgroup G U` stabilizes `U` setwise. -/
theorem image_smul_eq_self_of_mem_supportedSubgroup {G : Type v} {X : Type u} [Group G]
    [MulAction G X] {U : Set X} {f : G} (hf : f ∈ supportedSubgroup G U) :
    (f • ·) '' U = U := by
  ext y
  refine ⟨fun ⟨x, hx, hxEq⟩ ↦ hxEq ▸ smul_mem_of_mem_supportedSubgroup hf hx,
    fun hy ↦ ⟨f⁻¹ • y, smul_mem_of_mem_supportedSubgroup (Subgroup.inv_mem _ hf) hy,
      smul_inv_smul f y⟩⟩

/-- Canonical action of `MulAction.supportedSubgroup G U` on the subtype `U`. -/
instance instMulActionSupportedSubgroup {G : Type v} {X : Type u} [Group G] [MulAction G X]
    (U : Set X) : MulAction (supportedSubgroup G U) U where
  smul f x := ⟨f.1 • x.1, smul_mem_of_mem_supportedSubgroup f.2 x.2⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul f g x := Subtype.ext (mul_smul f.1 g.1 x.1)

/-- Coercion formula for the canonical action of `MulAction.supportedSubgroup G U` on `U`. -/
@[simp, grind =]
theorem coe_supportedSubgroup_smul {G : Type v} {X : Type u} [Group G] [MulAction G X]
    {U : Set X} (f : supportedSubgroup G U) (x : U) :
    ((f • x : U) : X) = f.1 • x.1 :=
  rfl

/-- Direct-image compatibility between the subtype action of `MulAction.supportedSubgroup G U` on
`U` and the ambient action of `G` on `X`. -/
theorem image_coe_smul_supportedSubgroup {G : Type v} {X : Type u} [Group G] [MulAction G X]
    {U : Set X} (f : supportedSubgroup G U) (S : Set U) :
    ((↑) '' ((f • ·) '' S) : Set X) = (f.1 • ·) '' ((↑) '' S : Set X) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, haS, rfl⟩, rfl⟩
    exact ⟨a.1, ⟨a, haS, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, haS, rfl⟩, rfl⟩
    exact ⟨f • a, ⟨a, haS, rfl⟩, rfl⟩

/-- Continuity of the canonical action of `MulAction.supportedSubgroup G U` on the subspace `U`. -/
instance instContinuousConstSMulSupportedSubgroup {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (U : Set X) :
    ContinuousConstSMul (supportedSubgroup G U) U where
  continuous_const_smul f :=
    ((continuous_const_smul f.1).comp continuous_subtype_val).subtype_mk _

/-- If `G` acts fully on `X` and `U ⊆ X` is clopen, then `MulAction.supportedSubgroup G U` acts
fully on the subspace `U`. -/
theorem ActsFully.supportedSubgroup {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {U : Set X} (hU : IsClopen U)
    (hG : ActsFully G X) :
    ActsFully (MulAction.supportedSubgroup G U) U := by
  rintro g₀ ⟨C, hCopen, hCcov, hCloc⟩
  let k : X ≃ₜ X := extendClopenHomeomorph hU g₀
  let C' : Set (Set X) := insert Uᶜ ((Set.image (Subtype.val : U → X)) '' C)
  have hC'open : ∀ W ∈ C', IsOpen W := by
    rintro W (rfl | ⟨V, hVC, rfl⟩)
    · exact hU.compl.isOpen
    · exact (hCopen V hVC).trans hU.isOpen
  have hC'cov : ⋃₀ C' = Set.univ := by
    ext x
    simp only [C', mem_sUnion, mem_insert_iff, mem_image, mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · obtain ⟨V, hVC, hxV⟩ := mem_sUnion.mp (hCcov ▸ mem_univ (⟨x, hxU⟩ : U))
      exact ⟨(↑) '' V, Or.inr ⟨V, hVC, rfl⟩, ⟨x, hxU⟩, hxV, rfl⟩
    · exact ⟨Uᶜ, Or.inl rfl, hxU⟩
  have hC'loc : ∀ W ∈ C', ∃ g : G, Set.EqOn (g • ·) k W := by
    rintro W (rfl | ⟨V, hVC, rfl⟩)
    · refine ⟨1, fun x hx ↦ ?_⟩
      change (1 : G) • x = k x
      rw [one_smul, extendClopenHomeomorph_apply_of_notMem hU g₀ hx]
    · obtain ⟨hV, hhV⟩ := hCloc V hVC
      refine ⟨hV.1, ?_⟩
      rintro _ ⟨x, hxV, rfl⟩
      calc
        hV.1 • (x : X) = ((hV • x : U) : X) := rfl
        _ = (g₀ x : X) := congrArg Subtype.val (hhV hxV)
        _ = k x := (extendClopenHomeomorph_apply_coe hU g₀ x).symm
  obtain ⟨k', hk'⟩ := hG k ⟨C', hC'open, hC'cov, hC'loc⟩
  have hk'mem : k' ∈ MulAction.supportedSubgroup G U :=
    mem_supportedSubgroup_iff.mpr fun x hx ↦
      (hk' x).trans (extendClopenHomeomorph_apply_of_notMem hU g₀ hx)
  refine ⟨⟨k', hk'mem⟩, fun x ↦ Subtype.ext ?_⟩
  exact (hk' x.1).trans (extendClopenHomeomorph_apply_coe hU g₀ x)

private lemma exists_supportedSubgroup_smul_eq_on_clopen {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (hG : ActsFully G X)
    {U : Set X} (hU : IsClopen U) {g : G} (hgU : (g • ·) '' U = U) :
    ∃ k ∈ supportedSubgroup G U, ∀ x ∈ U, k • x = g • x := by
  let H : X ≃ₜ X := extendClopenHomeomorph hU (restrictSmulHomeomorph g hgU)
  have hopen : ∀ W ∈ ({U, Uᶜ} : Set (Set X)), IsOpen W := by
    rintro W (rfl | rfl)
    · exact hU.isOpen
    · exact hU.compl.isOpen
  have hcov : ⋃₀ ({U, Uᶜ} : Set (Set X)) = Set.univ := by
    rw [sUnion_pair, union_compl_self]
  have hloc : ∀ W ∈ ({U, Uᶜ} : Set (Set X)), ∃ f : G, Set.EqOn (f • ·) H W := by
    rintro W (rfl | rfl)
    · exact ⟨g, fun x hx ↦
        (extendClopenHomeomorph_apply_coe hU (restrictSmulHomeomorph g hgU) ⟨x, hx⟩).symm⟩
    · refine ⟨1, fun x hx ↦ ?_⟩
      change (1 : G) • x = H x
      rw [one_smul, extendClopenHomeomorph_apply_of_notMem hU _ hx]
  obtain ⟨k, hk⟩ := hG H ⟨{U, Uᶜ}, hopen, hcov, hloc⟩
  refine ⟨k, mem_supportedSubgroup_iff.mpr fun x hx ↦
    (hk x).trans (extendClopenHomeomorph_apply_of_notMem hU _ hx), fun x hx ↦ ?_⟩
  exact (hk x).trans (extendClopenHomeomorph_apply_coe hU (restrictSmulHomeomorph g hgU) ⟨x, hx⟩)

/-- If `U` is a topological moiety of `X` and `G` fully emulates `X ≃ₜ X`, then
`MulAction.supportedSubgroup G U` fully emulates `U ≃ₜ U` via its canonical action on `U`. -/
theorem FullyEmulatesHomeo.supportedSubgroup {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {U : Set X} (hU : IsTopologicalMoiety U) (hG : FullyEmulatesHomeo G X) :
    FullyEmulatesHomeo (MulAction.supportedSubgroup G U) U := by
  refine ⟨emulatesHomeo_iff_fin.mpr fun n P Q hPdj hQdj hPcov hQcov hPM hQM ↦ ?_,
    hG.actsFully.supportedSubgroup hU.isClopen⟩
  let P' : Fin (n + 1) → Set X := Fin.cons Uᶜ fun i ↦ ((↑) '' P i : Set X)
  let Q' : Fin (n + 1) → Set X := Fin.cons Uᶜ fun i ↦ ((↑) '' Q i : Set X)
  have hcons_dj : ∀ (R : Fin n → Set U), Pairwise (Disjoint on R) →
      Pairwise (Disjoint on (Fin.cons Uᶜ fun i ↦ ((↑) '' R i : Set X) :
        Fin (n + 1) → Set X)) := by
    intro R hRdj i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j' =>
        exact disjoint_compl_left.mono_right (Subtype.coe_image_subset U (R j'))
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        exact disjoint_compl_right.mono_left (Subtype.coe_image_subset U (R i'))
      | succ j' =>
        have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.succ h)
        exact (hRdj hij').image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)
  have hcons_cov : ∀ (R : Fin n → Set U), (⋃ i, R i) = Set.univ →
      (⋃ k, (Fin.cons Uᶜ (fun i ↦ ((↑) '' R i : Set X)) : Fin (n + 1) → Set X) k) = Set.univ := by
    intro R hRcov
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hxU : x ∈ U
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hRcov ▸ mem_univ (⟨x, hxU⟩ : U))
      exact ⟨i.succ, ⟨x, hxU⟩, hxi, rfl⟩
    · exact ⟨0, hxU⟩
  have hP'M : ∀ k, IsTopologicalMoiety (P' k) :=
    Fin.cases hU.compl fun i ↦ hU.image_val (hPM i)
  have hQ'M : ∀ k, IsTopologicalMoiety (Q' k) :=
    Fin.cases hU.compl fun i ↦ hU.image_val (hQM i)
  obtain ⟨g, hg⟩ := emulatesHomeo_iff_fin.mp hG.emulatesHomeo (n + 1) P' Q'
    (hcons_dj P hPdj) (hcons_dj Q hQdj) (hcons_cov P hPcov) (hcons_cov Q hQcov) hP'M hQ'M
  have hgUc : (g • ·) '' Uᶜ = Uᶜ := hg 0
  have hgU : (g • ·) '' U = U := by
    rw [← compl_compl U, image_smul_compl, hgUc, compl_compl]
  obtain ⟨k, hkmem, hkeq⟩ := exists_supportedSubgroup_smul_eq_on_clopen hG.actsFully hU.isClopen hgU
  refine ⟨⟨k, hkmem⟩, fun i ↦ Subtype.val_injective.image_injective ?_⟩
  rw [image_coe_smul_supportedSubgroup]
  have heq_img : (k • ·) '' ((↑) '' P i : Set X) = (g • ·) '' ((↑) '' P i : Set X) :=
    image_congr fun x hx ↦ hkeq x (Subtype.coe_image_subset U (P i) hx)
  exact heq_img.trans (hg i.succ)

/-- Specialization of supported-subgroup full emulation to `κ`-homeoclastic spaces: if `X` is
`κ`-homeoclastic, `U ⊆ X` is a topological moiety, and `G` fully emulates `X ≃ₜ X`, then `U` is
`κ`-homeoclastic and `MulAction.supportedSubgroup G U` fully emulates `U ≃ₜ U`. -/
theorem FullyEmulatesHomeo.supportedSubgroup_of_isKappaHomeoclastic {κ : Cardinal.{u}}
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : IsKappaHomeoclastic κ X) {U : Set X}
    (hU : IsTopologicalMoiety U) (hG : FullyEmulatesHomeo G X) :
    IsKappaHomeoclastic κ U ∧ FullyEmulatesHomeo (MulAction.supportedSubgroup G U) U := by
  obtain ⟨e⟩ := hU.nonempty_homeomorph
  exact ⟨(Homeomorph.isKappaHomeoclastic_iff e (κ := κ)).mpr hX, hG.supportedSubgroup hU⟩

end SupportedSubgroup

/-! ### 3. Small-Support Generation over Three-Moiety Partitions -/

section SmallSupportGeneration

private lemma exists_supported_smul_eq_of_moieties_in {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [IsHomeoclastic X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : FullyEmulatesHomeo G X) {V S T M₁ M₂ : Set X}
    (hV : IsTopologicalMoiety V) (hS : IsTopologicalMoiety S) (hT : IsTopologicalMoiety T)
    (hSV : S ⊆ V) (hTV : T ⊆ V)
    (hM₁ : IsTopologicalMoiety M₁) (hM₁sub : M₁ ⊆ V \ S)
    (hM₂ : IsTopologicalMoiety M₂) (hM₂sub : M₂ ⊆ V \ T) :
    ∃ h ∈ supportedSubgroup G V, (h • ·) '' S = T := by
  have hS_in : IsTopologicalMoiety ((↑) ⁻¹' S : Set V) :=
    isTopologicalMoiety_preimage_of_diff_contains_moiety hSV hS hV hM₁ hM₁sub
  have hT_in : IsTopologicalMoiety ((↑) ⁻¹' T : Set V) :=
    isTopologicalMoiety_preimage_of_diff_contains_moiety hTV hT hV hM₂ hM₂sub
  obtain ⟨h, hh⟩ := (hG.supportedSubgroup hV).emulatesHomeo.exists_image_smul_eq hS_in hT_in
  refine ⟨h.1, h.2, ?_⟩
  have himg := congrArg (Set.image (Subtype.val : V → X)) hh
  rwa [image_coe_smul_supportedSubgroup, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hSV, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hTV] at himg

private lemma isTopologicalMoiety_union_half {X : Type u} [TopologicalSpace X] [IsHomeoclastic X]
    {A B C B₁ B₂ : Set X}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hcov : A ∪ B ∪ C = Set.univ)
    (hA : IsTopologicalMoiety A) (hC : IsTopologicalMoiety C)
    (hB₁ : IsTopologicalMoiety B₁) (hB₂ : IsTopologicalMoiety B₂)
    (hdjB : Disjoint B₁ B₂) (hBunion : B₁ ∪ B₂ = B) :
    IsTopologicalMoiety (A ∪ B₁) := by
  have hB₁sub : B₁ ⊆ B := hBunion ▸ subset_union_left
  have hB₂sub : B₂ ⊆ B := hBunion ▸ subset_union_right
  have hdj₁ : Disjoint (A ∪ B₁) (C ∪ B₂) := by
    refine Disjoint.union_left (Disjoint.union_right hAC (hAB.mono_right hB₂sub))
      (Disjoint.union_right (hBC.mono_left hB₁sub) hdjB)
  have hcov₁ : (A ∪ B₁) ∪ (C ∪ B₂) = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    have hx : x ∈ A ∪ B ∪ C := hcov ▸ mem_univ x
    rw [← hBunion] at hx
    rcases hx with ((hxA | (hxB₁ | hxB₂)) | hxC)
    · exact Or.inl (Or.inl hxA)
    · exact Or.inl (Or.inr hxB₁)
    · exact Or.inr (Or.inr hxB₂)
    · exact Or.inr (Or.inl hxC)
  have hcompl : (A ∪ B₁)ᶜ = C ∪ B₂ := by
    ext x
    exact ⟨fun hx ↦ (hcov₁ ▸ mem_univ x).resolve_left hx,
      fun hx hx' ↦ hdj₁.le_bot ⟨hx', hx⟩⟩
  have hcl₁ : IsClopen (A ∪ B₁) := hA.isClopen.union hB₁.isClopen
  have hcl₂ : IsClopen (C ∪ B₂) := hC.isClopen.union hB₂.isClopen
  obtain ⟨e₁⟩ :=
    (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hcl₁).mpr ⟨A, subset_union_left, hA⟩
  obtain ⟨e₂⟩ :=
    (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hcl₂).mpr ⟨C, subset_union_left, hC⟩
  exact isTopologicalMoiety_iff.mpr ⟨hcl₁, ⟨e₁⟩, ⟨(_root_.Homeomorph.setCongr hcompl).trans e₂⟩⟩

private lemma exists_image_subset_of_moiety_subset {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [IsHomeoclastic X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : FullyEmulatesHomeo G X) {A B C B₁ B₂ D : Set X}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (hcov : A ∪ B ∪ C = Set.univ)
    (hA : IsTopologicalMoiety A) (hB : IsTopologicalMoiety B) (hC : IsTopologicalMoiety C)
    (hB₁ : IsTopologicalMoiety B₁) (hB₂ : IsTopologicalMoiety B₂)
    (hdjB : Disjoint B₁ B₂) (hBunion : B₁ ∪ B₂ = B)
    (hD : IsTopologicalMoiety D) (hDsub : D ⊆ A ∪ B₁) :
    ∃ h ∈ supportedSubgroup G (A ∪ B) ⊔ supportedSubgroup G (B ∪ C),
      A ∪ C ⊆ (h • ·) '' D := by
  have hAB₁_moiety : IsTopologicalMoiety (A ∪ B₁) :=
    isTopologicalMoiety_union_half hAB hAC hBC hcov hA hC hB₁ hB₂ hdjB hBunion
  have hAB_eq : A ∪ B = Cᶜ := by
    ext x
    exact ⟨fun hx hxC ↦ (Disjoint.union_left hAC hBC).le_bot ⟨hx, hxC⟩,
      fun hxC ↦ (hcov ▸ mem_univ x).resolve_right hxC⟩
  have hBC_eq : B ∪ C = Aᶜ := by
    ext x
    exact ⟨fun hx hxA ↦ (Disjoint.union_right hAB hAC).le_bot ⟨hxA, hx⟩,
      fun hxA ↦ by
        rcases hcov ▸ mem_univ x with (hxA' | hxB) | hxC
        · exact (hxA hxA').elim
        · exact Or.inl hxB
        · exact Or.inr hxC⟩
  have hAB_moiety : IsTopologicalMoiety (A ∪ B) := hAB_eq ▸ hC.compl
  have hBC_moiety : IsTopologicalMoiety (B ∪ C) := hBC_eq ▸ hA.compl
  have hAB₁_clast : IsHomeoclastic ↥(A ∪ B₁) := hAB₁_moiety.isHomeoclastic
  let D' : Set ↥(A ∪ B₁) := (↑) ⁻¹' D
  have hD'_cl : IsClopen D' := hD.isClopen.preimage continuous_subtype_val
  have hD'_img : ((↑) '' D' : Set X) = D := by
    rw [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hDsub]
  obtain ⟨eD⟩ := hD.nonempty_homeomorph
  obtain ⟨eAB₁⟩ := hAB₁_moiety.nonempty_homeomorph
  have hD'_homeo : Nonempty (↥D' ≃ₜ ↥(A ∪ B₁)) :=
    ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage D').trans
      ((_root_.Homeomorph.setCongr hD'_img).trans (eD.trans eAB₁.symm))⟩
  obtain ⟨E_sub, hED', hE_sub⟩ :=
    (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hD'_cl).mp hD'_homeo
  let E : Set X := (↑) '' E_sub
  have hE_moiety : IsTopologicalMoiety E := hAB₁_moiety.image_val hE_sub
  have hED : E ⊆ D := by
    rintro _ ⟨x, hxE, rfl⟩
    exact hED' hxE
  obtain ⟨F, G₀, hFG₀, hFG₀_union, hF_moiety, hG₀_moiety⟩ := exists_moiety_partition_two hE_moiety
  have hFE : F ⊆ E := hFG₀_union ▸ subset_union_left
  have hB₁B : B₁ ⊆ B := hBunion ▸ subset_union_left
  have hB₂B : B₂ ⊆ B := hBunion ▸ subset_union_right
  have hAB₁_AB : A ∪ B₁ ⊆ A ∪ B := union_subset_union_right A hB₁B
  have hF_AB₁ : F ⊆ A ∪ B₁ := hFE.trans (hED.trans hDsub)
  have hF_AB : F ⊆ A ∪ B := hF_AB₁.trans hAB₁_AB
  have hB₂_diff_F : B₂ ⊆ (A ∪ B) \ F := fun x hxB₂ ↦
    ⟨Or.inr (hB₂B hxB₂), fun hxF ↦
      (Disjoint.union_left (hAB.mono_right hB₂B) hdjB).le_bot ⟨hF_AB₁ hxF, hxB₂⟩⟩
  have hB_diff_A : B ⊆ (A ∪ B) \ A := fun x hxB ↦ ⟨Or.inr hxB, fun hxA ↦ hAB.le_bot ⟨hxA, hxB⟩⟩
  obtain ⟨h₁, hh₁_mem, hh₁F⟩ := exists_supported_smul_eq_of_moieties_in hG hAB_moiety hF_moiety hA
    hF_AB subset_union_left hB₂ hB₂_diff_F hB hB_diff_A
  let G₁ : Set X := (h₁ • ·) '' G₀
  have hG₁_moiety : IsTopologicalMoiety G₁ :=
    (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul h₁)).mpr hG₀_moiety
  have hdj_FG₁ : Disjoint A G₁ := by
    rw [← hh₁F]
    exact hFG₀.image (_root_.MulAction.injective h₁).injOn (subset_univ _) (subset_univ _)
  have hG₁_BC : G₁ ⊆ B ∪ C := by
    rw [hBC_eq]
    exact hdj_FG₁.subset_compl_left
  have hG₁_AB : G₁ ⊆ A ∪ B := by
    have hG₀_AB : G₀ ⊆ A ∪ B :=
      (hFG₀_union ▸ subset_union_right).trans ((hED.trans hDsub).trans hAB₁_AB)
    calc
      G₁ ⊆ (h₁ • ·) '' (A ∪ B) := image_mono hG₀_AB
      _ = A ∪ B := image_smul_eq_self_of_mem_supportedSubgroup hh₁_mem
  have hC_diff_G₁ : C ⊆ (B ∪ C) \ G₁ := fun x hxC ↦
    ⟨Or.inr hxC, fun hxG₁ ↦ (Disjoint.union_left hAC hBC).le_bot ⟨hG₁_AB hxG₁, hxC⟩⟩
  have hB_diff_C : B ⊆ (B ∪ C) \ C := fun x hxB ↦ ⟨Or.inl hxB, fun hxC ↦ hBC.le_bot ⟨hxB, hxC⟩⟩
  obtain ⟨h₂, hh₂_mem, hh₂G₁⟩ := exists_supported_smul_eq_of_moieties_in hG hBC_moiety hG₁_moiety
    hC hG₁_BC subset_union_right hC hC_diff_G₁ hB hB_diff_C
  have hh₂A : (h₂ • ·) '' A = A := by
    have hfix : ∀ x ∈ A, h₂ • x = x := fun x hxA ↦
      mem_supportedSubgroup_iff.mp hh₂_mem x (by rw [hBC_eq]; exact not_not.mpr hxA)
    ext y
    refine ⟨?_, fun hyA ↦ ⟨y, hyA, hfix y hyA⟩⟩
    rintro ⟨x, hxA, rfl⟩
    change h₂ • x ∈ A
    rwa [hfix x hxA]
  refine ⟨h₂ * h₁, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hh₂_mem) (Subgroup.mem_sup_left hh₁_mem)
  · have hE_img : ((h₂ * h₁) • ·) '' E = A ∪ C := by
      have hmul_eq : ((h₂ * h₁) • · : X → X) = (h₂ • ·) ∘ (h₁ • ·) := funext (mul_smul h₂ h₁)
      rw [hmul_eq, image_comp, ← hFG₀_union, image_union, hh₁F, image_union, hh₂A, hh₂G₁]
    exact hE_img ▸ image_mono hED

/-- If `X` is homeoclastic, `G` fully emulates `X ≃ₜ X`, and `{A, B, C}` is a partition of `X`
into three topological moieties, then `G_{A ∪ B}` and `G_{B ∪ C}` generate `G`. -/
theorem FullyEmulatesHomeo.supportedSubgroup_sup_eq_top {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [IsHomeoclastic X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : FullyEmulatesHomeo G X) {A B C : Set X}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : A ∪ B ∪ C = Set.univ)
    (hA : IsTopologicalMoiety A) (hB : IsTopologicalMoiety B) (hC : IsTopologicalMoiety C) :
    MulAction.supportedSubgroup G (A ∪ B) ⊔ MulAction.supportedSubgroup G (B ∪ C) = ⊤ := by
  let H : Subgroup G := MulAction.supportedSubgroup G (A ∪ B) ⊔
    MulAction.supportedSubgroup G (B ∪ C)
  change H = ⊤
  rw [eq_top_iff]
  intro g _
  have hAB_eq : A ∪ B = Cᶜ := by
    ext x
    exact ⟨fun hx hxC ↦ (Disjoint.union_left hAC hBC).le_bot ⟨hx, hxC⟩,
      fun hxC ↦ (hcov ▸ mem_univ x).resolve_right hxC⟩
  have hBC_eq : B ∪ C = Aᶜ := by
    ext x
    exact ⟨fun hx hxA ↦ (Disjoint.union_right hAB hAC).le_bot ⟨hxA, hx⟩,
      fun hxA ↦ by
        rcases hcov ▸ mem_univ x with (hxA' | hxB) | hxC
        · exact (hxA hxA').elim
        · exact Or.inl hxB
        · exact Or.inr hxC⟩
  have hAC_eq : A ∪ C = Bᶜ := by
    ext x
    exact ⟨fun hx hxB ↦
        hx.elim (fun hxA ↦ hAB.le_bot ⟨hxA, hxB⟩) (fun hxC ↦ hBC.le_bot ⟨hxB, hxC⟩),
      fun hxB ↦ by
        rcases hcov ▸ mem_univ x with (hxA | hxB') | hxC
        · exact Or.inl hxA
        · exact (hxB hxB').elim
        · exact Or.inr hxC⟩
  have hAB_moiety : IsTopologicalMoiety (A ∪ B) := hAB_eq ▸ hC.compl
  have hBC_moiety : IsTopologicalMoiety (B ∪ C) := hBC_eq ▸ hA.compl
  obtain ⟨B₁, B₂, hdjB, hBunion, hB₁, hB₂⟩ := exists_moiety_partition_two hB
  have hB₁B : B₁ ⊆ B := hBunion ▸ subset_union_left
  have hB₂B : B₂ ⊆ B := hBunion ▸ subset_union_right
  let Cg : Set X := (g • ·) '' C
  have hCg : IsTopologicalMoiety Cg :=
    (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul g)).mpr hC
  have hCg_clast : IsHomeoclastic Cg := hCg.isHomeoclastic
  let W₁ : Set Cg := (↑) ⁻¹' (A ∪ B₁)
  let W₂ : Set Cg := (↑) ⁻¹' (C ∪ B₂)
  have hW₁_cl : IsClopen W₁ := (hA.isClopen.union hB₁.isClopen).preimage continuous_subtype_val
  have hW₂_cl : IsClopen W₂ := (hC.isClopen.union hB₂.isClopen).preimage continuous_subtype_val
  have hdj_ambient : Disjoint (A ∪ B₁) (C ∪ B₂) :=
    Disjoint.union_left (Disjoint.union_right hAC (hAB.mono_right hB₂B))
      (Disjoint.union_right (hBC.mono_left hB₁B) hdjB)
  have hcov_ambient : (A ∪ B₁) ∪ (C ∪ B₂) = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    have hx : x ∈ A ∪ B ∪ C := hcov ▸ mem_univ x
    rw [← hBunion] at hx
    rcases hx with ((hxA | (hxB₁ | hxB₂)) | hxC)
    · exact Or.inl (Or.inl hxA)
    · exact Or.inl (Or.inr hxB₁)
    · exact Or.inr (Or.inr hxB₂)
    · exact Or.inr (Or.inl hxC)
  have hW_dj : Disjoint W₁ W₂ := hdj_ambient.preimage Subtype.val
  have hW_cov : W₁ ∪ W₂ = Set.univ := by
    rw [← preimage_union, hcov_ambient, preimage_univ]
  have hex_sub : ∃ h ∈ H, ((h * g) • ·) '' (A ∪ B) ⊆ B := by
    rcases IsHomeoclastic.homeomorph_or_homeomorph_of_clopen_partition hW₁_cl hW₂_cl hW_dj hW_cov
      with hW₁X | hW₂X
    · obtain ⟨D_sub, hDW₁, hD_sub⟩ :=
        (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hW₁_cl).mp hW₁X
      let D : Set X := (↑) '' D_sub
      have hD : IsTopologicalMoiety D := hCg.image_val hD_sub
      have hDCg : D ⊆ Cg := Subtype.coe_image_subset Cg D_sub
      have hDAB₁ : D ⊆ A ∪ B₁ := by rintro _ ⟨x, hx, rfl⟩; exact hDW₁ hx
      obtain ⟨h, hhH, hhD⟩ := exists_image_subset_of_moiety_subset hG hAB hAC hBC hcov hA hB hC
        hB₁ hB₂ hdjB hBunion hD hDAB₁
      refine ⟨h, hhH, ?_⟩
      have hsub_C : A ∪ C ⊆ ((h * g) • ·) '' C := by
        have hmul_eq : ((h * g) • · : X → X) = (h • ·) ∘ (g • ·) := funext (mul_smul h g)
        rw [hmul_eq, image_comp]
        exact hhD.trans (image_mono hDCg)
      rw [hAB_eq, image_smul_compl, ← compl_compl B, ← hAC_eq, compl_subset_compl]
      exact hsub_C
    · obtain ⟨D_sub, hDW₂, hD_sub⟩ :=
        (IsHomeoclastic.clopen_homeomorph_iff_exists_moiety hW₂_cl).mp hW₂X
      let D : Set X := (↑) '' D_sub
      have hD : IsTopologicalMoiety D := hCg.image_val hD_sub
      have hDCg : D ⊆ Cg := Subtype.coe_image_subset Cg D_sub
      have hDCB₂ : D ⊆ C ∪ B₂ := by rintro _ ⟨x, hx, rfl⟩; exact hDW₂ hx
      have hcov_symm : C ∪ B ∪ A = Set.univ := by
        ext x
        simpa [mem_union, or_left_comm, or_comm, or_assoc] using (hcov ▸ mem_univ x : x ∈ A ∪ B ∪ C)
      obtain ⟨h, hhH_symm, hhD⟩ := exists_image_subset_of_moiety_subset hG hBC.symm hAC.symm
        hAB.symm hcov_symm hC hB hA hB₂ hB₁ hdjB.symm (union_comm B₂ B₁ ▸ hBunion) hD hDCB₂
      have hhH : h ∈ H := by
        rwa [union_comm C B, union_comm B A, sup_comm] at hhH_symm
      refine ⟨h, hhH, ?_⟩
      have hsub_C : A ∪ C ⊆ ((h * g) • ·) '' C := by
        have hmul_eq : ((h * g) • · : X → X) = (h • ·) ∘ (g • ·) := funext (mul_smul h g)
        rw [hmul_eq, image_comp, union_comm A C]
        exact hhD.trans (image_mono hDCg)
      rw [hAB_eq, image_smul_compl, ← compl_compl B, ← hAC_eq, compl_subset_compl]
      exact hsub_C
  obtain ⟨h₀, hh₀H, hh₀_sub⟩ := hex_sub
  let S₀ : Set X := ((h₀ * g) • ·) '' (A ∪ B)
  have hS₀_moiety : IsTopologicalMoiety S₀ :=
    (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul (h₀ * g))).mpr hAB_moiety
  have hC_diff_B : C ⊆ (B ∪ C) \ B := fun x hxC ↦ ⟨Or.inr hxC, fun hxB ↦ hBC.le_bot ⟨hxB, hxC⟩⟩
  have hC_diff_B₁ : C ⊆ (B ∪ C) \ B₁ := fun x hxC ↦
    ⟨Or.inr hxC, fun hxB₁ ↦ hBC.le_bot ⟨hB₁B hxB₁, hxC⟩⟩
  obtain ⟨h₃, hh₃_mem, hh₃B⟩ := exists_supported_smul_eq_of_moieties_in hG hBC_moiety hB hB₁
    subset_union_left (hB₁B.trans subset_union_left) hC hC_diff_B hC hC_diff_B₁
  let S₁ : Set X := (h₃ • ·) '' S₀
  have hS₁_moiety : IsTopologicalMoiety S₁ :=
    (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul h₃)).mpr hS₀_moiety
  have hS₁_B₁ : S₁ ⊆ B₁ := hh₃B ▸ image_mono hh₀_sub
  have hS₁_AB : S₁ ⊆ A ∪ B := hS₁_B₁.trans (hB₁B.trans subset_union_right)
  have hAB₁_moiety : IsTopologicalMoiety (A ∪ B₁) :=
    isTopologicalMoiety_union_half hAB hAC hBC hcov hA hC hB₁ hB₂ hdjB hBunion
  have hB₂_diff_S₁ : B₂ ⊆ (A ∪ B) \ S₁ := fun x hxB₂ ↦
    ⟨Or.inr (hB₂B hxB₂), fun hxS₁ ↦ hdjB.le_bot ⟨hS₁_B₁ hxS₁, hxB₂⟩⟩
  have hB₂_diff_AB₁ : B₂ ⊆ (A ∪ B) \ (A ∪ B₁) := fun x hxB₂ ↦
    ⟨Or.inr (hB₂B hxB₂), fun hx ↦
      hx.elim (fun hxA ↦ hAB.le_bot ⟨hxA, hB₂B hxB₂⟩) (fun hxB₁ ↦ hdjB.le_bot ⟨hxB₁, hxB₂⟩)⟩
  obtain ⟨h₄, hh₄_mem, hh₄S₁⟩ := exists_supported_smul_eq_of_moieties_in hG hAB_moiety hS₁_moiety
    hAB₁_moiety hS₁_AB (union_subset_union_right A hB₁B) hB₂ hB₂_diff_S₁ hB₂ hB₂_diff_AB₁
  obtain ⟨h₅, hh₅_mem, hh₅B₁⟩ := exists_supported_smul_eq_of_moieties_in hG hBC_moiety hB₁ hB
    (hB₁B.trans subset_union_left) subset_union_left hC hC_diff_B₁ hC hC_diff_B
  have hh₅A : (h₅ • ·) '' A = A := by
    have hfix : ∀ x ∈ A, h₅ • x = x := fun x hxA ↦
      mem_supportedSubgroup_iff.mp hh₅_mem x (by rw [hBC_eq]; exact not_not.mpr hxA)
    ext y
    refine ⟨?_, fun hyA ↦ ⟨y, hyA, hfix y hyA⟩⟩
    rintro ⟨x, hxA, rfl⟩
    change h₅ • x ∈ A
    rwa [hfix x hxA]
  let h : G := h₅ * h₄ * h₃ * h₀
  have hhH : h ∈ H := Subgroup.mul_mem _
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mem_sup_right hh₅_mem) (Subgroup.mem_sup_left hh₄_mem))
      (Subgroup.mem_sup_right hh₃_mem))
    hh₀H
  have hh_stab : ((h * g) • ·) '' (A ∪ B) = A ∪ B := by
    have hmul_eq : ((h * g) • · : X → X) = (h₅ • ·) ∘ (h₄ • ·) ∘ (h₃ • ·) ∘ ((h₀ * g) • ·) := by
      ext x
      simp [h, mul_smul]
    rw [hmul_eq, image_comp, image_comp, image_comp]
    change (h₅ • ·) '' ((h₄ • ·) '' S₁) = A ∪ B
    rw [hh₄S₁, image_union, hh₅A, hh₅B₁]
  have hh_stab_C : ((h * g) • ·) '' C = C := by
    have hcompl_C : C = (A ∪ B)ᶜ := by rw [hAB_eq, compl_compl]
    rw [hcompl_C, image_smul_compl, hh_stab]
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    exists_supportedSubgroup_smul_eq_on_clopen hG.actsFully hAB_moiety.isClopen hh_stab
  obtain ⟨z, hz_mem, hz_eq⟩ :=
    exists_supportedSubgroup_smul_eq_on_clopen hG.actsFully hC.isClopen hh_stab_C
  have hyH : y ∈ H := Subgroup.mem_sup_left hy_mem
  have hzH : z ∈ H := Subgroup.mem_sup_right (supportedSubgroup_mono subset_union_right hz_mem)
  have hyz_eq : ∀ x : X, (y * z) • x = (h * g) • x := fun x ↦ by
    by_cases hxAB : x ∈ A ∪ B
    · have hxC : x ∉ C := fun hxC ↦ (Disjoint.union_left hAC hBC).le_bot ⟨hxAB, hxC⟩
      rw [mul_smul, mem_supportedSubgroup_iff.mp hz_mem x hxC, hy_eq x hxAB]
    · have hxC : x ∈ C := by
        rw [hAB_eq, mem_compl_iff, not_not] at hxAB
        exact hxAB
      have hzx : z • x = (h * g) • x := hz_eq x hxC
      have hzxC : z • x ∈ C := hzx ▸ hh_stab_C ▸ mem_image_of_mem _ hxC
      have hzxAB : z • x ∉ A ∪ B := fun hmem ↦
        (Disjoint.union_left hAC hBC).le_bot ⟨hmem, hzxC⟩
      rw [mul_smul, mem_supportedSubgroup_iff.mp hy_mem (z • x) hzxAB, hzx]
  let k : G := (y * z)⁻¹ * (h * g)
  have hk_mem : k ∈ MulAction.supportedSubgroup G (A ∪ B) :=
    mem_supportedSubgroup_iff.mpr fun x _ ↦ by
      change ((y * z)⁻¹ * (h * g)) • x = x
      rw [mul_smul, inv_smul_eq_iff, hyz_eq x]
  have hkH : k ∈ H := Subgroup.mem_sup_left hk_mem
  have hhgH : h * g ∈ H := by
    have heq : (y * z) * k = h * g := mul_inv_cancel_left (y * z) (h * g)
    exact heq ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ hyH hzH) hkH
  have hg_eq : h⁻¹ * (h * g) = g := inv_mul_cancel_left h g
  exact hg_eq ▸ Subgroup.mul_mem _ (Subgroup.inv_mem _ hhH) hhgH

end SmallSupportGeneration

/-! ### 4. Action on TM Ultrafilters, Maximality of Stabilizers, and Main Theorem -/
section TMUltrafilterAction

lemma isTMFilter_map_smul {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) {F : Filter X} (hF : IsTMFilter F) :
    IsTMFilter (Filter.map (g • ·) F) := by
  rw [isTMFilter_def]
  have hne : (Filter.map (g • ·) F).NeBot :=
    let _ : F.NeBot := hF.neBot; Filter.map_neBot
  obtain ⟨B, hBM, hFB⟩ := hF.exists_subbase
  refine ⟨hne, (Set.image (g • ·)) '' B, ?_, ?_⟩
  · rintro _ ⟨M, hMB, rfl⟩
    exact (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul g)).mpr (hBM hMB)
  · refine le_antisymm ?_ ?_
    · rw [Filter.le_generate_iff]
      rintro _ ⟨M, hMB, rfl⟩
      change (g • ·) '' M ∈ Filter.map (g • ·) F
      rw [Filter.mem_map, preimage_image_eq M (_root_.MulAction.injective g), hFB]
      exact Filter.mem_generate_of_mem hMB
    · intro S hS
      change S ∈ Filter.map (g • ·) F at hS
      rw [Filter.mem_map, preimage_smul_eq_image_inv_smul, hFB] at hS
      have himg_eq : (g • ·) '' ((g⁻¹ • ·) '' S) = S := by ext x; simp [smul_inv_smul]
      rw [← himg_eq]
      have hT : ∀ T, T ∈ Filter.generate B →
          (g • ·) '' T ∈ Filter.generate ((Set.image (g • ·)) '' B) := fun T hTB ↦ by
        induction hTB with
        | basic h => exact Filter.mem_generate_of_mem ⟨_, h, rfl⟩
        | univ =>
          rw [Set.image_univ, (_root_.MulAction.surjective g).range_eq]
          exact Filter.univ_mem
        | superset _ hsub ih => exact Filter.mem_of_superset ih (image_mono hsub)
        | inter _ _ ih₁ ih₂ =>
          rw [image_inter (_root_.MulAction.injective g)]
          exact Filter.inter_mem ih₁ ih₂
      exact hT ((g⁻¹ • ·) '' S) hS

/-- Action of a group `G` acting by homeomorphisms on `X` on the bundled topological moiety filters
`TMFilter X`, given by pushing filters forward along `x ↦ g • x`. -/
instance instMulActionTMFilter {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : MulAction G (TMFilter X) where
  smul g F := ⟨Filter.map (g • ·) F.toFilter, isTMFilter_map_smul g F.isTMFilter⟩
  one_smul F := TMFilter.toFilter_injective <| by
    change Filter.map ((1 : G) • ·) F.toFilter = F.toFilter
    simp only [one_smul]; exact Filter.map_id
  mul_smul g₁ g₂ F := TMFilter.toFilter_injective <| by
    change Filter.map ((g₁ * g₂) • ·) F.toFilter =
      Filter.map (g₁ • ·) (Filter.map (g₂ • ·) F.toFilter)
    simp only [mul_smul, Filter.map_map, Function.comp_def]

/-- Action of a group `G` acting by homeomorphisms on `X` on the bundled topological moiety
ultrafilters `TMUltrafilter X`, sending `F` to the filter of images `{(g • ·) '' U | U ∈ F}`. -/
instance instMulActionTMUltrafilter {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] : MulAction G (TMUltrafilter X) where
  smul g F :=
    { toTMFilter := g • F.toTMFilter
      mem_or_compl_mem := fun {A} hA ↦ by
        have hA' : IsTopologicalMoiety ((g⁻¹ • ·) '' A) :=
          (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul g⁻¹)).mpr hA
        rcases F.mem_or_compl_mem hA' with hmem | hcmem
        · exact Or.inl (by
            change A ∈ Filter.map (g • ·) F.toFilter
            rwa [Filter.mem_map, preimage_smul_eq_image_inv_smul])
        · rw [← image_smul_compl] at hcmem
          exact Or.inr (by
            change Aᶜ ∈ Filter.map (g • ·) F.toFilter
            rwa [Filter.mem_map, preimage_smul_eq_image_inv_smul]) }
  one_smul F := TMUltrafilter.toFilter_injective <| by
    change Filter.map ((1 : G) • ·) F.toFilter = F.toFilter
    simp only [one_smul]; exact Filter.map_id
  mul_smul g₁ g₂ F := TMUltrafilter.toFilter_injective <| by
    change Filter.map ((g₁ * g₂) • ·) F.toFilter =
      Filter.map (g₁ • ·) (Filter.map (g₂ • ·) F.toFilter)
    simp only [mul_smul, Filter.map_map, Function.comp_def]

/-- The underlying filter of `g • F` is `Filter.map (g • ·) F.toFilter`. -/
@[simp]
theorem toFilter_smul_tmUltrafilter {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (F : TMUltrafilter X) :
    (g • F).toFilter = Filter.map (g • ·) F.toFilter := rfl

/-- Membership characterization for `g • F` on `TMUltrafilter X`: `s ∈ g • F` if and only if
`(g⁻¹ • ·) '' s ∈ F`. -/
@[simp, grind =]
theorem mem_smul_tmUltrafilter_iff {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {g : G} {F : TMUltrafilter X} {s : Set X} :
    s ∈ g • F ↔ (g⁻¹ • ·) '' s ∈ F := by
  rw [← TMUltrafilter.mem_toFilter, toFilter_smul_tmUltrafilter, Filter.mem_map,
    preimage_smul_eq_image_inv_smul, TMUltrafilter.mem_toFilter]

/-- Forward-image membership law for `g • F`: `(g • ·) '' U ∈ g • F` if and only if `U ∈ F`. -/
theorem image_smul_mem_smul_tmUltrafilter_iff {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] (g : G)
    {F : TMUltrafilter X} {U : Set X} : (g • ·) '' U ∈ g • F ↔ U ∈ F := by
  rw [mem_smul_tmUltrafilter_iff]
  have heq : (g⁻¹ • ·) '' ((g • ·) '' U) = U := by ext x; simp [inv_smul_smul]
  rw [heq]

/-- Set-level description `(g • F : Set (Set X)) = {(g • ·) '' U | U ∈ F}` of the action on
`TMUltrafilter X`. -/
theorem coe_smul_tmUltrafilter {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (F : TMUltrafilter X) :
    ((g • F : TMUltrafilter X) : Set (Set X)) = (Set.image (g • ·)) '' (F : Set (Set X)) := by
  ext s
  simp only [SetLike.mem_coe, mem_smul_tmUltrafilter_iff, mem_image]
  refine ⟨fun hs ↦ ⟨(g⁻¹ • ·) '' s, hs, by ext x; simp [smul_inv_smul]⟩, ?_⟩
  rintro ⟨U, hUF, rfl⟩
  have heq : (g⁻¹ • ·) '' ((g • ·) '' U) = U := by ext x; simp [inv_smul_smul]
  rwa [heq]

/-- The stabilizer subgroup `G_F` in `G` of a topological moiety ultrafilter
`F : TMUltrafilter X`. -/
@[expose]
def tmUltrafilterStabilizer (G : Type v) {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : TMUltrafilter X) : Subgroup G :=
  _root_.MulAction.stabilizer G F
/-- Definitional unfolding of `MulAction.tmUltrafilterStabilizer` as `MulAction.stabilizer G F`. -/
theorem tmUltrafilterStabilizer_def (G : Type v) {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (F : TMUltrafilter X) :
    tmUltrafilterStabilizer G F = _root_.MulAction.stabilizer G F := rfl

/-- Membership characterization for `MulAction.tmUltrafilterStabilizer`. -/
@[simp, grind =]
theorem mem_tmUltrafilterStabilizer_iff {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {F : TMUltrafilter X} {h : G} :
    h ∈ tmUltrafilterStabilizer G F ↔ h • F = F := _root_.MulAction.mem_stabilizer_iff

/-- Moiety characterization of membership in `MulAction.tmUltrafilterStabilizer`: `h ∈ G_F` if and
only if `(h • ·) '' U ∈ F` for every topological moiety `U ∈ F`. -/
theorem mem_tmUltrafilterStabilizer_iff_moieties {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {F : TMUltrafilter X} {h : G} :
    h ∈ tmUltrafilterStabilizer G F ↔
      ∀ U : Set X, IsTopologicalMoiety U → U ∈ F → (h • ·) '' U ∈ F := by
  rw [mem_tmUltrafilterStabilizer_iff]
  refine ⟨fun hh U _ hUF ↦ hh ▸ (image_smul_mem_smul_tmUltrafilter_iff h).mpr hUF, fun hmo ↦ ?_⟩
  apply TMUltrafilter.toFilter_injective
  refine ((isTMUltrafilter_iff_maximal F.isTMFilter).mp F.isTMUltrafilter
    (h • F).toFilter (h • F).isTMFilter ?_).symm
  change (h • F).toFilter ≤ F.toFilter
  rw [F.isTMFilter.eq_generate_moieties, Filter.le_generate_iff]
  rintro U ⟨hU, hUF⟩
  change U ∈ Filter.map (h • ·) F.toFilter
  rw [Filter.mem_map, preimage_smul_eq_image_inv_smul]
  have hUinv : IsTopologicalMoiety ((h⁻¹ • ·) '' U) :=
    (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul h⁻¹)).mpr hU
  by_contra hnot
  have hcmem : ((h⁻¹ • ·) '' U)ᶜ ∈ F.toFilter := (F.mem_or_compl_mem hUinv).resolve_left hnot
  have heq : (h • ·) '' ((h⁻¹ • ·) '' U)ᶜ = Uᶜ := by
    rw [image_smul_compl]
    congr 1
    ext x
    simp [smul_inv_smul]
  have hUc : Uᶜ ∈ F := heq ▸ hmo _ hUinv.compl hcmem
  have hemp : (∅ : Set X) ∈ F.toFilter := inter_compl_self U ▸ Filter.inter_mem hUF hUc
  exact Filter.empty_notMem F.toFilter hemp

/-- Whenever `U ∈ F`, every element supported in `Uᶜ` stabilizes the TM ultrafilter `F`. -/
theorem supportedSubgroup_compl_le_tmUltrafilterStabilizer {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {F : TMUltrafilter X}
    {U : Set X} (hUF : U ∈ F) :
    supportedSubgroup G Uᶜ ≤ tmUltrafilterStabilizer G F := by
  intro g hg
  rw [mem_tmUltrafilterStabilizer_iff_moieties]
  intro M _ hMF
  have hfix : ∀ x ∈ U, g • x = x := fun x hxU ↦
    mem_supportedSubgroup_iff.mp hg x (not_not.mpr hxU)
  have hsub : M ∩ U ⊆ (g • ·) '' M := fun x ⟨hxM, hxU⟩ ↦ ⟨x, hxM, hfix x hxU⟩
  exact Filter.mem_of_superset (Filter.inter_mem hMF hUF) hsub

private lemma mem_or_mem_of_union_mem_tmUltrafilter {X : Type u} [TopologicalSpace X]
    {F : TMUltrafilter X} {A B : Set X} (hA : IsTopologicalMoiety A) (hB : IsTopologicalMoiety B)
    (hAB : A ∪ B ∈ F) :
    A ∈ F ∨ B ∈ F := by
  rcases F.mem_or_compl_mem hA with hAF | hAcF
  · exact Or.inl hAF
  · rcases F.mem_or_compl_mem hB with hBF | hBcF
    · exact Or.inr hBF
    · exfalso
      have hc : (A ∪ B)ᶜ ∈ F.toFilter := by
        rw [compl_union]
        exact Filter.inter_mem hAcF hBcF
      have hemp : (∅ : Set X) ∈ F.toFilter :=
        inter_compl_self (A ∪ B) ▸ Filter.inter_mem hAB hc
      exact Filter.empty_notMem F.toFilter hemp

/-- If `X` is homeoclastic and `G` fully emulates `X ≃ₜ X`, then the stabilizer `G_F` of every
topological moiety ultrafilter `F : TMUltrafilter X` is a maximal subgroup of `G`. -/
theorem FullyEmulatesHomeo.isCoatom_tmUltrafilterStabilizer {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [IsHomeoclastic X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : FullyEmulatesHomeo G X) (F : TMUltrafilter X) :
    IsCoatom (tmUltrafilterStabilizer G F) := by
  refine ⟨?_, fun H hH ↦ ?_⟩
  · intro htop
    obtain ⟨M, hM⟩ := IsHomeoclastic.exists_isTopologicalMoiety (X := X)
    have hex : ∃ U : Set X, IsTopologicalMoiety U ∧ U ∈ F := by
      rcases F.mem_or_compl_mem hM with hMF | hMcF
      · exact ⟨M, hM, hMF⟩
      · exact ⟨Mᶜ, hM.compl, hMcF⟩
    obtain ⟨U, hU, hUF⟩ := hex
    obtain ⟨g, hg⟩ := hG.emulatesHomeo.exists_image_smul_eq hU hU.compl
    have hg_mem : g ∈ tmUltrafilterStabilizer G F := htop ▸ Subgroup.mem_top g
    have hUcF : Uᶜ ∈ F :=
      hg ▸ (mem_tmUltrafilterStabilizer_iff_moieties.mp hg_mem) U hU hUF
    have hemp : (∅ : Set X) ∈ F.toFilter := inter_compl_self U ▸ Filter.inter_mem hUF hUcF
    exact Filter.empty_notMem F.toFilter hemp
  · obtain ⟨h, hhH, hhnot⟩ := IsConcreteLE.exists_of_lt hH
    rw [mem_tmUltrafilterStabilizer_iff_moieties] at hhnot
    push Not at hhnot
    obtain ⟨U, hU, hUF, hUhF⟩ := hhnot
    let Uh : Set X := (h • ·) '' U
    have hUh : IsTopologicalMoiety Uh :=
      (Homeomorph.isTopologicalMoiety_image (_root_.Homeomorph.smul h)).mpr hU
    have hUhcF : Uhᶜ ∈ F := (F.mem_or_compl_mem hUh).resolve_left hUhF
    have hUc_le_H : MulAction.supportedSubgroup G Uᶜ ≤ H :=
      (supportedSubgroup_compl_le_tmUltrafilterStabilizer hUF).trans hH.le
    have hUhc_le_H : MulAction.supportedSubgroup G Uhᶜ ≤ H := by
      have hconj : (MulAction.supportedSubgroup G Uᶜ).map (MulAut.conj h : G →* G) =
          MulAction.supportedSubgroup G Uhᶜ := by
        rw [supportedSubgroup_map_conj, image_smul_compl]
      rw [← hconj, Subgroup.map_le_iff_le_comap]
      intro f hf
      rw [Subgroup.mem_comap]
      change (MulAut.conj h) f ∈ H
      rw [MulAut.conj_apply]
      exact H.mul_mem (H.mul_mem hhH (hUc_le_H hf)) (H.inv_mem hhH)
    obtain ⟨A, B, hAB, hAB_eq, hA, hB⟩ := exists_moiety_partition_two hUh.compl
    have hAUh : Disjoint A Uh :=
      disjoint_compl_left.mono_left (hAB_eq ▸ subset_union_left)
    have hBUh : Disjoint B Uh :=
      disjoint_compl_left.mono_left (hAB_eq ▸ subset_union_right)
    have hcov : A ∪ B ∪ Uh = Set.univ := by
      rw [hAB_eq, compl_union_self]
    have hAB_le_H : MulAction.supportedSubgroup G (A ∪ B) ≤ H := hAB_eq.symm ▸ hUhc_le_H
    rcases mem_or_mem_of_union_mem_tmUltrafilter hA hB (hAB_eq.symm ▸ hUhcF) with hAF | hBF
    · have hAc_eq : Aᶜ = B ∪ Uh := by
        ext x
        exact ⟨fun hxA ↦ by
            rcases hcov ▸ mem_univ x with (hxA' | hxB) | hxUh
            · exact (hxA hxA').elim
            · exact Or.inl hxB
            · exact Or.inr hxUh,
          fun hx hxA ↦ (Disjoint.union_right hAB hAUh).le_bot ⟨hxA, hx⟩⟩
      have hBUh_le_H : MulAction.supportedSubgroup G (B ∪ Uh) ≤ H :=
        hAc_eq ▸ (supportedSubgroup_compl_le_tmUltrafilterStabilizer hAF).trans hH.le
      have htop := FullyEmulatesHomeo.supportedSubgroup_sup_eq_top hG hAB hAUh hBUh hcov hA hB hUh
      exact top_unique (htop ▸ sup_le hAB_le_H hBUh_le_H)
    · have hBc_eq : Bᶜ = A ∪ Uh := by
        ext x
        exact ⟨fun hxB ↦ by
            rcases hcov ▸ mem_univ x with (hxA | hxB') | hxUh
            · exact Or.inl hxA
            · exact (hxB hxB').elim
            · exact Or.inr hxUh,
          fun hx hxB ↦ (Disjoint.union_right hAB.symm hBUh).le_bot ⟨hxB, hx⟩⟩
      have hAUh_le_H : MulAction.supportedSubgroup G (A ∪ Uh) ≤ H :=
        hBc_eq ▸ (supportedSubgroup_compl_le_tmUltrafilterStabilizer hBF).trans hH.le
      have hcov' : B ∪ A ∪ Uh = Set.univ := union_comm B A ▸ hcov
      have htop :=
        FullyEmulatesHomeo.supportedSubgroup_sup_eq_top hG hAB.symm hBUh hAUh hcov' hB hA hUh
      exact top_unique (htop ▸ sup_le (union_comm B A ▸ hAB_le_H) hAUh_le_H)

/-- If `X` is homeoclastic and `G` fully emulates `X ≃ₜ X`, then distinct topological moiety
ultrafilters on `X` have distinct stabilizer subgroups in `G`. -/
theorem FullyEmulatesHomeo.tmUltrafilterStabilizer_injective {G : Type v} {X : Type u} [Group G]
    [TopologicalSpace X] [IsHomeoclastic X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : FullyEmulatesHomeo G X) :
    Injective (tmUltrafilterStabilizer G (X := X)) := by
  intro F₁ F₂ hstab
  by_contra hne
  have hex_diff : ∃ U : Set X, IsTopologicalMoiety U ∧ U ∈ F₁ ∧ U ∉ F₂ := by
    by_contra hsub
    push Not at hsub
    have hle : F₂.toFilter ≤ F₁.toFilter := by
      rw [F₁.isTMFilter.eq_generate_moieties, Filter.le_generate_iff]
      rintro U ⟨hU, hUF₁⟩
      exact hsub U hU hUF₁
    exact hne (TMUltrafilter.toFilter_injective
      ((isTMUltrafilter_iff_maximal F₁.isTMFilter).mp F₁.isTMUltrafilter F₂.toFilter
        F₂.isTMFilter hle))
  obtain ⟨U, hU, hUF₁, hUF₂⟩ := hex_diff
  have hUcF₂ : Uᶜ ∈ F₂ := (F₂.mem_or_compl_mem hU).resolve_left hUF₂
  have hGU_le : MulAction.supportedSubgroup G U ≤ tmUltrafilterStabilizer G F₁ := by
    have hle₂ := supportedSubgroup_compl_le_tmUltrafilterStabilizer (G := G) hUcF₂
    rwa [compl_compl, ← hstab] at hle₂
  obtain ⟨A, B, hAB, hAB_eq, hA, hB⟩ := exists_moiety_partition_two hU
  have hswap_contra : ∀ {M₁ M₂ : Set X}, Disjoint M₁ M₂ → M₁ ∪ M₂ = U →
      IsTopologicalMoiety M₁ → IsTopologicalMoiety M₂ → M₁ ∈ F₁ → False := by
    intro M₁ M₂ hdj hunion hM₁ hM₂ hM₁F₁
    have hM₁U : M₁ ⊆ U := hunion ▸ subset_union_left
    have hM₂U : M₂ ⊆ U := hunion ▸ subset_union_right
    have hM₂_diff : M₂ ⊆ U \ M₁ := fun x hx ↦ ⟨hM₂U hx, fun hx₁ ↦ hdj.le_bot ⟨hx₁, hx⟩⟩
    have hM₁_diff : M₁ ⊆ U \ M₂ := fun x hx ↦ ⟨hM₁U hx, fun hx₂ ↦ hdj.le_bot ⟨hx, hx₂⟩⟩
    obtain ⟨g, hgU, hg_eq⟩ := exists_supported_smul_eq_of_moieties_in hG hU hM₁ hM₂
      hM₁U hM₂U hM₂ hM₂_diff hM₁ hM₁_diff
    have hgF₁ : g ∈ tmUltrafilterStabilizer G F₁ := hGU_le hgU
    have hM₂F₁ : M₂ ∈ F₁ :=
      hg_eq ▸ (mem_tmUltrafilterStabilizer_iff_moieties.mp hgF₁) M₁ hM₁ hM₁F₁
    have hemp : (∅ : Set X) ∈ F₁.toFilter := hdj.inter_eq ▸ Filter.inter_mem hM₁F₁ hM₂F₁
    exact Filter.empty_notMem F₁.toFilter hemp
  rcases mem_or_mem_of_union_mem_tmUltrafilter hA hB (hAB_eq.symm ▸ hUF₁) with hAF₁ | hBF₁
  · exact hswap_contra hAB hAB_eq hA hB hAF₁
  · exact hswap_contra hAB.symm (union_comm B A ▸ hAB_eq) hB hA hBF₁

/-- Universe-polymorphic lower bound on maximal subgroups: if `X` is `κ`-homeoclastic and `G`
fully emulates `X ≃ₜ X`, then `G` possesses at least `2 ^ (2 ^ κ)` maximal subgroups. -/
theorem FullyEmulatesHomeo.lift_two_pow_two_pow_le_card_maximalSubgroups {κ : Cardinal.{u}}
    {G : Type v} {X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsKappaHomeoclastic κ X) (hG : FullyEmulatesHomeo G X) :
    (2 : Cardinal.{max u v}) ^ ((2 : Cardinal.{max u v}) ^ Cardinal.lift.{v} κ) ≤
      Cardinal.lift.{u} #{M : Subgroup G | IsCoatom M} := by
  have _ : IsHomeoclastic X := hX.isHomeoclastic
  let ι : TMUltrafilter X → {M : Subgroup G | IsCoatom M} := fun F ↦
    ⟨tmUltrafilterStabilizer G F, hG.isCoatom_tmUltrafilterStabilizer F⟩
  have hι : Injective ι := fun F₁ F₂ h ↦
    hG.tmUltrafilterStabilizer_injective (congrArg Subtype.val h)
  have hle₁ : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) ≤ #(TMUltrafilter X) :=
    two_pow_two_pow_le_card_tmUltrafilter hX
  have hle₂ : Cardinal.lift.{v} #(TMUltrafilter X) ≤
      Cardinal.lift.{u} #{M : Subgroup G | IsCoatom M} :=
    Cardinal.lift_mk_le_lift_mk_of_injective hι
  calc
    (2 : Cardinal.{max u v}) ^ ((2 : Cardinal.{max u v}) ^ Cardinal.lift.{v} κ)
      = Cardinal.lift.{v} ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ)) := by
          simp
    _ ≤ Cardinal.lift.{v} #(TMUltrafilter X) := Cardinal.lift_le.mpr hle₁
    _ ≤ Cardinal.lift.{u} #{M : Subgroup G | IsCoatom M} := hle₂

/-- Same-universe lower bound on maximal subgroups: if `X` is `κ`-homeoclastic and `G` fully
emulates `X ≃ₜ X`, then `G` possesses at least `2 ^ (2 ^ κ)` maximal subgroups. -/
theorem FullyEmulatesHomeo.two_pow_two_pow_le_card_maximalSubgroups {κ : Cardinal.{u}}
    {G X : Type u} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsKappaHomeoclastic κ X) (hG : FullyEmulatesHomeo G X) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) ≤ #{M : Subgroup G | IsCoatom M} := by
  simpa only [Cardinal.lift_id] using
    FullyEmulatesHomeo.lift_two_pow_two_pow_le_card_maximalSubgroups hX hG

/-- If `X` is Hausdorff with a topological basis `B` of cardinality at most `κ` (`ℵ₀ ≤ κ`) and a
group `G` acts by homeomorphisms on `X` with action kernel of cardinality at most `2 ^ κ`, then
`#G ≤ 2 ^ κ`. -/
theorem card_group_le_two_pow_of_isTopologicalBasis {κ : Cardinal.{u}} {G X : Type u} [Group G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X]
    (hκ : ℵ₀ ≤ κ) {B : Set (Set X)} (hB : IsTopologicalBasis B) (hBcard : #B ≤ κ)
    (hker : #(toHomeomorphHom G X).ker ≤ (2 : Cardinal.{u}) ^ κ) :
    #G ≤ (2 : Cardinal.{u}) ^ κ := by
  have hX_le : #X ≤ 2 ^ κ := by
    let ψ : X → Set B := fun x ↦ {U : B | x ∈ U.1}
    have hψ : Injective ψ := fun x y hxy ↦ by
      by_contra hne
      obtain ⟨U, hUB, hxU, hUy⟩ :=
        hB.exists_subset_of_mem_open (mem_compl_singleton_iff.mpr hne) isOpen_compl_singleton
      have hyU : y ∈ U := by have hmem : (⟨U, hUB⟩ : B) ∈ ψ x := hxU; rwa [hxy] at hmem
      exact mem_compl_singleton_iff.mp (hUy hyU) rfl
    calc
      #X ≤ #(Set B) := Cardinal.mk_le_of_injective hψ
      _ = 2 ^ #B := Cardinal.mk_set
      _ ≤ 2 ^ κ := Cardinal.power_le_power_left two_ne_zero hBcard
  let Bne := {U : B // U.1.Nonempty}
  let sel : Bne → X := fun U ↦ U.2.some
  let D : Set X := range sel
  have hD_dense : Dense D :=
    hB.dense_iff.mpr fun U hUB hUne ↦
      ⟨sel ⟨⟨U, hUB⟩, hUne⟩, hUne.some_mem, ⟨⟨U, hUB⟩, hUne⟩, rfl⟩
  have hD_le : #D ≤ κ :=
    (Cardinal.mk_range_le (f := sel)).trans ((Cardinal.mk_subtype_le _).trans hBcard)
  let φ := toHomeomorphHom G X
  have hrange_le : #φ.range ≤ 2 ^ κ := by
    let res : φ.range → (D → X) := fun h d ↦ h.1 d.1
    have hres : Injective res := fun h₁ h₂ heq ↦ Subtype.ext <| _root_.Homeomorph.ext fun x ↦ by
      have heq_on : Set.EqOn h₁.1 h₂.1 D := fun d hd ↦ congrFun heq ⟨d, hd⟩
      have hclosed : IsClosed {z : X | h₁.1 z = h₂.1 z} :=
        isClosed_eq h₁.1.continuous h₂.1.continuous
      exact (hD_dense.closure_eq ▸ closure_minimal heq_on hclosed) (mem_univ x)
    have h2ne : (2 : Cardinal.{u}) ^ κ ≠ 0 := Cardinal.power_ne_zero κ two_ne_zero
    calc
      #φ.range ≤ #(D → X) := Cardinal.mk_le_of_injective hres
      _ = #X ^ #D := by simpa only [Cardinal.lift_id] using Cardinal.mk_arrow D X
      _ ≤ (2 ^ κ) ^ #D := Cardinal.power_le_power_right hX_le
      _ ≤ (2 ^ κ) ^ κ := Cardinal.power_le_power_left h2ne hD_le
      _ = 2 ^ (κ * κ) := (Cardinal.power_mul).symm
      _ = 2 ^ κ := by rw [Cardinal.mul_eq_self hκ]
  have hG_eq : #G = #φ.range * #φ.ker := by
    rw [Cardinal.mk_congr (Subgroup.groupEquivQuotientProdSubgroup (s := φ.ker)),
      Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  calc
    #G = #φ.range * #φ.ker := hG_eq
    _ ≤ (2 ^ κ) * (2 ^ κ) := mul_le_mul' hrange_le hker
    _ = 2 ^ (κ + κ) := (Cardinal.power_add 2 κ κ).symm
    _ = 2 ^ κ := by rw [Cardinal.add_eq_self hκ]

/-- Under the hypotheses of `MulAction.card_group_le_two_pow_of_isTopologicalBasis`, the group `G`
has at most `2 ^ (2 ^ κ)` maximal subgroups. -/
theorem card_maximalSubgroups_le_two_pow_two_pow_of_isTopologicalBasis {κ : Cardinal.{u}}
    {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hκ : ℵ₀ ≤ κ) {B : Set (Set X)} (hB : IsTopologicalBasis B) (hBcard : #B ≤ κ)
    (hker : #(toHomeomorphHom G X).ker ≤ (2 : Cardinal.{u}) ^ κ) :
    #{M : Subgroup G | IsCoatom M} ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) := by
  have hG := card_group_le_two_pow_of_isTopologicalBasis hκ hB hBcard hker
  calc
    #{M : Subgroup G | IsCoatom M} ≤ #(Subgroup G) := Cardinal.mk_subtype_le _
    _ ≤ #(Set G) := Cardinal.mk_le_of_injective SetLike.coe_injective
    _ = 2 ^ #G := Cardinal.mk_set
    _ ≤ 2 ^ (2 ^ κ) := Cardinal.power_le_power_left two_ne_zero hG

/-- If `X` is `κ`-homeoclastic with a topological basis of cardinality at most `κ` and `G` fully
emulates `X ≃ₜ X` with action kernel of cardinality at most `2 ^ κ`, then `G` has exactly
`2 ^ (2 ^ κ)` maximal subgroups. -/
theorem FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow_of_le {κ : Cardinal.{u}}
    {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsKappaHomeoclastic κ X) (hG : FullyEmulatesHomeo G X)
    (hbasis : ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B ≤ κ)
    (hker : #(toHomeomorphHom G X).ker ≤ (2 : Cardinal.{u}) ^ κ) :
    #{M : Subgroup G | IsCoatom M} = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) := by
  have _ : IsHomeoclastic X := hX.isHomeoclastic
  obtain ⟨B, hB, hBle⟩ := hbasis
  exact le_antisymm
    (card_maximalSubgroups_le_two_pow_two_pow_of_isTopologicalBasis hX.aleph0_le hB hBle hker)
    (FullyEmulatesHomeo.two_pow_two_pow_le_card_maximalSubgroups hX hG)

/-- Main maximal-subgroup cardinality theorem: if `X` is `κ`-homeoclastic with a topological basis
of cardinality `κ` and `G` fully emulates `X ≃ₜ X` with action kernel of cardinality at most
`2 ^ κ`, then `G` has precisely `2 ^ (2 ^ κ)` maximal subgroups. -/
theorem FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow {κ : Cardinal.{u}}
    {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsKappaHomeoclastic κ X) (hG : FullyEmulatesHomeo G X)
    (hbasis : ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ)
    (hker : #(toHomeomorphHom G X).ker ≤ (2 : Cardinal.{u}) ^ κ) :
    #{M : Subgroup G | IsCoatom M} = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) := by
  obtain ⟨B, hB, hBeq⟩ := hbasis
  exact FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow_of_le hX hG ⟨B, hB, hBeq.le⟩
    hker

end TMUltrafilterAction
end MulAction

namespace Homeomorph
/-- For any `κ`-homeoclastic space `X`, the homeomorphism group `X ≃ₜ X` has at least
`2 ^ (2 ^ κ)` maximal subgroups. -/
theorem two_pow_two_pow_le_card_maximalSubgroups {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] (hX : IsKappaHomeoclastic κ X) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) ≤
      #{M : Subgroup (X ≃ₜ X) | IsCoatom M} :=
  MulAction.FullyEmulatesHomeo.two_pow_two_pow_le_card_maximalSubgroups hX
    (fullyEmulatesHomeo_self X)

/-- For any `κ`-homeoclastic space `X` possessing a topological basis of cardinality `κ`, the
homeomorphism group `X ≃ₜ X` has precisely `2 ^ (2 ^ κ)` maximal subgroups. -/
theorem card_maximalSubgroups_eq_two_pow_two_pow {κ : Cardinal.{u}} {X : Type u}
    [TopologicalSpace X] (hX : IsKappaHomeoclastic κ X)
    (hbasis : ∃ B : Set (Set X), IsTopologicalBasis B ∧ #B = κ) :
    #{M : Subgroup (X ≃ₜ X) | IsCoatom M} = (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ κ) := by
  refine MulAction.FullyEmulatesHomeo.card_maximalSubgroups_eq_two_pow_two_pow hX
    (fullyEmulatesHomeo_self X) hbasis ?_
  rw [ker_toHomeomorphHom_self, Cardinal.mk_eq_one]
  exact one_le_two.trans (Cardinal.self_le_power (2 : Cardinal.{u})
    (Cardinal.one_le_aleph0.trans hX.aleph0_le))

end Homeomorph
end Papers.arxiv_2608_28211
