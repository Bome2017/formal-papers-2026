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

public import Papers.arxiv_2608_28211.ClopenSpaces
public import Papers.arxiv_2608_28211.FullEmulation

import Papers.arxiv_2608_28211.HighlyTransitive
import PaperLib.Topology.Homeomorph.Gluing
import TauCeti.Topology.Homeomorph.Congr

/-!
# Proper Full-Emulation Examples, Maximal Subgroup Counts, and Cantor Point Stabilizers

This module formalizes the concrete proper subgroups that fully emulate homeomorphism groups, the
exact maximal subgroup counts of `2 ^ 𝔠` across concrete $\aleph_0$-homeoclastic spaces, and the
point-stabilizer structure of Cantor space from Section 2 of S. Bardyla, L. Elliott, and
Y. Péresse, *Maximal subgroups of homeomorphism groups* (`arXiv:2608.28211v1`), proved in Lean with
standard axioms.

## Main declarations

- **Prefix-replacement subgroups on sequence spaces (`PiNat`, `Homeomorph`)**:
  - `PiNat.mem_wordCylinder_iff_exists_prependWord`, `PiNat.prefixSubgroup`,
    `PiNat.prefixSubgroup_def`, `PiNat.mem_prefixSubgroup_iff`,
    `PiNat.mem_prefixSubgroup_iff_exists_prependWord`, `PiNat.actsFully_prefixSubgroup`.
  - `Homeomorph.cantorPrefixSubgroup`, `Homeomorph.cantorPrefixSubgroup_def`,
    `Homeomorph.mem_cantorPrefixSubgroup_iff`, `Homeomorph.cantorPrefixSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_cantorPrefixSubgroup`.
  - `Homeomorph.bairePrefixSubgroup`, `Homeomorph.bairePrefixSubgroup_def`,
    `Homeomorph.mem_bairePrefixSubgroup_iff`, `Homeomorph.bairePrefixSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_bairePrefixSubgroup`,
    `Homeomorph.card_maximalSubgroups_bairePrefixSubgroup`.
- **Local order-isomorphism subgroup on `ℚ` (`Homeomorph`)**:
  - `Homeomorph.ratLocalOrderIsoSubgroup`, `Homeomorph.ratLocalOrderIsoSubgroup_def`,
    `Homeomorph.mem_ratLocalOrderIsoSubgroup_iff`,
    `Homeomorph.mem_ratLocalOrderIsoSubgroup_iff_strictMonoOn`,
    `Homeomorph.mem_ratLocalOrderIsoSubgroup_iff_orderIso`.
  - `Homeomorph.ratLocalOrderIsoSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_ratLocalOrderIsoSubgroup`,
    `Homeomorph.card_maximalSubgroups_ratLocalOrderIsoSubgroup`.
- **Exact `2 ^ 𝔠` maximal subgroup counts (`Homeomorph`, `Equiv.Perm`)**:
  - `Homeomorph.natHomeomorphMulEquivPerm`, `Homeomorph.natHomeomorphMulEquivPerm_apply`,
    `Homeomorph.natHomeomorphMulEquivPerm_symm_apply`, `Homeomorph.card_maximalSubgroups_nat`,
    `Equiv.Perm.card_maximalSubgroups_nat`.
  - `Homeomorph.card_maximalSubgroups_rat`, `Homeomorph.card_maximalSubgroups_baire`,
    `Homeomorph.card_maximalSubgroups_nat_prod_cantor`,
    `Homeomorph.card_maximalSubgroups_iio_omega0_sq`,
    `Homeomorph.card_maximalSubgroups_sorgenfreyLine`.
- **Cantor space point stabilizers and two-step generation (`Homeomorph`)**:
  - `Homeomorph.isCoatom_stabilizer_cantor`,
    `Homeomorph.continuum_le_card_maximalSubgroups_cantor`.
  - `Homeomorph.cantorPointStabilizerMulEquiv`,
    `Homeomorph.cantorPointStabilizerMulEquiv_apply_puncturedCantorHomeomorph`,
    `Homeomorph.card_maximalSubgroups_cantorPointStabilizer`,
    `Homeomorph.exists_two_pow_continuum_two_step_generators_cantor`.

## Source correspondence

- Section 2 (`Moieties.tex`, lines 257–307):
  - Example 2.8 (`Moieties.tex`, lines 257–266):
    `PiNat.prefixSubgroup`, `Homeomorph.cantorPrefixSubgroup`,
    `Homeomorph.cantorPrefixSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_cantorPrefixSubgroup`,
    `Homeomorph.bairePrefixSubgroup`, `Homeomorph.bairePrefixSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_bairePrefixSubgroup`,
    `Homeomorph.card_maximalSubgroups_bairePrefixSubgroup`,
    `Homeomorph.ratLocalOrderIsoSubgroup`,
    `Homeomorph.mem_ratLocalOrderIsoSubgroup_iff_orderIso`,
    `Homeomorph.ratLocalOrderIsoSubgroup_ne_top`,
    `Homeomorph.fullyEmulatesHomeo_ratLocalOrderIsoSubgroup`,
    `Homeomorph.card_maximalSubgroups_ratLocalOrderIsoSubgroup`.
  - Corollary 2.10 (`Moieties.tex`, lines 284–298):
    - (1) `Homeomorph.natHomeomorphMulEquivPerm`, `Homeomorph.card_maximalSubgroups_nat`,
      `Equiv.Perm.card_maximalSubgroups_nat`;
    - (2) `Homeomorph.card_maximalSubgroups_rat`;
    - (3) `Homeomorph.card_maximalSubgroups_baire`;
    - (4) `Homeomorph.card_maximalSubgroups_nat_prod_cantor`;
    - (5) `Homeomorph.card_maximalSubgroups_iio_omega0_sq`;
    - (6) `Homeomorph.card_maximalSubgroups_sorgenfreyLine`.
  - Post-Question 2.11 Cantor point-stabilizer discussion (`Moieties.tex`, lines 305–307):
    `Homeomorph.isCoatom_stabilizer_cantor`,
    `Homeomorph.continuum_le_card_maximalSubgroups_cantor`,
    `Homeomorph.cantorPointStabilizerMulEquiv`,
    `Homeomorph.card_maximalSubgroups_cantorPointStabilizer`,
    `Homeomorph.exists_two_pow_continuum_two_step_generators_cantor`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal Filter Ordinal Topology
open Function Set OnePoint

universe u v

namespace Papers.arxiv_2608_28211

open scoped Papers.arxiv_2608_28211.MulAction
open Papers.arxiv_2608_28211.TopologicalSpace
open _root_.TopologicalSpace (IsTopologicalBasis countableBasis isBasis_countableBasis
  countable_countableBasis isTopologicalBasis_of_isOpen_of_nhds SorgenfreyLine
  exists_countable_dense)

/-! ### Private cardinal, basis, and cylinder-gluing helpers -/

section PrivateHelpers

private lemma ker_toHomeomorphHom_subgroup_eq_bot {X : Type u} [TopologicalSpace X]
    (H : Subgroup (X ≃ₜ X)) :
    (MulAction.toHomeomorphHom H X).ker = ⊥ := by
  ext g
  rw [MulAction.mem_ker_toHomeomorphHom_iff, Subgroup.mem_bot]
  exact ⟨fun h ↦ Subtype.ext (_root_.Homeomorph.ext h), fun h x ↦ by subst h; rfl⟩

private lemma one_le_two_pow_aleph0 :
    (1 : Cardinal.{u}) ≤ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) :=
  one_le_two.trans (Cardinal.self_le_power (2 : Cardinal.{u}) Cardinal.one_le_aleph0)

private lemma card_maximalSubgroups_eq_of_secondCountable {G X : Type u} [Group G]
    [TopologicalSpace X] [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : IsKappaHomeoclastic ℵ₀ X) (hG : MulAction.FullyEmulatesHomeo G X)
    (hker : #(MulAction.toHomeomorphHom G X).ker ≤ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) :
    #{M : Subgroup G | IsCoatom M} = 2 ^ Cardinal.continuum.{u} := by
  rw [← Cardinal.two_power_aleph0]
  exact hG.card_maximalSubgroups_eq_two_pow_two_pow_of_le hX
    ⟨countableBasis X, isBasis_countableBasis X,
      Cardinal.le_aleph0_iff_set_countable.mpr (countable_countableBasis X)⟩
    hker

private lemma card_maximalSubgroups_homeomorph_of_secondCountable {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X] (hX : IsKappaHomeoclastic ℵ₀ X) :
    #{M : Subgroup (X ≃ₜ X) | IsCoatom M} = 2 ^ Cardinal.continuum.{u} := by
  refine card_maximalSubgroups_eq_of_secondCountable hX (Homeomorph.fullyEmulatesHomeo_self X) ?_
  rw [Homeomorph.ker_toHomeomorphHom_self, Cardinal.mk_eq_one]
  exact one_le_two_pow_aleph0

private lemma card_maximalSubgroups_subgroup_of_secondCountable {X : Type u}
    [TopologicalSpace X] [SecondCountableTopology X] (hX : IsKappaHomeoclastic ℵ₀ X)
    {H : Subgroup (X ≃ₜ X)} (hH : MulAction.FullyEmulatesHomeo H X) :
    #{M : Subgroup H | IsCoatom M} = 2 ^ Cardinal.continuum.{u} := by
  refine card_maximalSubgroups_eq_of_secondCountable hX hH ?_
  rw [ker_toHomeomorphHom_subgroup_eq_bot, Cardinal.mk_eq_one]
  exact one_le_two_pow_aleph0

private lemma secondCountableTopology_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y] (e : X ≃ₜ Y) :
    SecondCountableTopology X := by
  let B : Set (Set Y) := countableBasis Y
  have hBbasis : IsTopologicalBasis B := isBasis_countableBasis Y
  have hBcnt : B.Countable := countable_countableBasis Y
  have hXbasis : IsTopologicalBasis ((preimage e) '' B) := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (by rintro _ ⟨V, hVB, rfl⟩; exact (hBbasis.isOpen hVB).preimage e.continuous)
      fun x U hxU hU ↦ ?_
    obtain ⟨V, hVB, hexV, hVsub⟩ :=
      hBbasis.exists_subset_of_mem_open (show e x ∈ e '' U from ⟨x, hxU, rfl⟩)
        (e.isOpen_image.mpr hU)
    refine ⟨e ⁻¹' V, ⟨V, hVB, rfl⟩, hexV, fun z hz ↦ ?_⟩
    obtain ⟨w, hwU, hwe⟩ := hVsub hz
    exact e.injective hwe ▸ hwU
  exact ⟨⟨(preimage e) '' B, hBcnt.image _, hXbasis.eq_generateFrom⟩⟩

private lemma card_maximalSubgroups_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    #{M : Subgroup G | IsCoatom M} = #{N : Subgroup H | IsCoatom N} := by
  let oIso : Subgroup G ≃o Subgroup H := MulEquiv.mapSubgroup e
  exact Cardinal.mk_congr
    { toFun := fun M ↦ ⟨oIso M.1, (oIso.isCoatom_iff M.1).mpr M.2⟩
      invFun := fun N ↦ ⟨oIso.symm N.1, (oIso.symm.isCoatom_iff N.1).mpr N.2⟩
      left_inv := fun M ↦ Subtype.ext (oIso.symm_apply_apply M.1)
      right_inv := fun N ↦ Subtype.ext (oIso.apply_symm_apply N.1) }

private lemma exists_sup_closure_singleton_eq_top_of_isCoatom {G : Type u} [Group G]
    {M : Subgroup G} (hM : IsCoatom M) :
    ∃ g : G, M ⊔ Subgroup.closure {g} = ⊤ := by
  obtain ⟨g, _, hg⟩ : ∃ g ∈ (⊤ : Subgroup G), g ∉ M :=
    not_subset.mp fun hsub ↦ hM.1 (top_unique hsub)
  refine ⟨g, hM.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦ hg ?_)⟩
  rw [hEq]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure (mem_singleton g))

end PrivateHelpers

/-! ### 1. Prefix-Replacement Subgroups on Sequence Spaces (`PiNat`, `Homeomorph`) -/

namespace PiNat
open _root_.PiNat

/-- A sequence `x : ℕ → α` lies in `PiNat.wordCylinder p` if and only if `p` is a finite prefix of
`x`, i.e., `x = PiNat.prependWord p z` for some tail sequence `z : ℕ → α`. -/
theorem mem_wordCylinder_iff_exists_prependWord {α : Type*} {p : List α} {x : ℕ → α} :
    x ∈ wordCylinder p ↔ ∃ z : ℕ → α, x = prependWord p z := by
  rw [← range_prependWord, mem_range]
  simp only [eq_comm]

/-- The prefix-replacement subgroup of `(ℕ → α) ≃ₜ (ℕ → α)`, consisting of all homeomorphisms `g`
such that for every sequence `x : ℕ → α` there exist finite words `p, q : List α` with
`x ∈ PiNat.wordCylinder p` and `g (PiNat.prependWord p y) = PiNat.prependWord q y` for all
`y : ℕ → α`. -/
@[expose]
def prefixSubgroup (α : Type*) [TopologicalSpace α] : Subgroup ((ℕ → α) ≃ₜ (ℕ → α)) where
  carrier := {g : (ℕ → α) ≃ₜ (ℕ → α) | ∀ x : ℕ → α, ∃ p q : List α,
    x ∈ wordCylinder p ∧ ∀ y : ℕ → α, g (prependWord p y) = prependWord q y}
  one_mem' x := ⟨[], [], by simp, fun _ ↦ rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ x := by
    obtain ⟨p₂, q₂, hxp₂, h₂⟩ := hg₂ x
    obtain ⟨z, rfl⟩ := mem_wordCylinder_iff_exists_prependWord.mp hxp₂
    have hg₂x : g₂ (prependWord p₂ z) ∈ wordCylinder q₂ := by
      rw [h₂ z]; exact prependWord_mem_wordCylinder q₂ z
    obtain ⟨p₁, q₁, hg₂p₁, h₁⟩ := hg₁ (g₂ (prependWord p₂ z))
    rcases prefix_or_prefix_of_mem_wordCylinder hg₂x hg₂p₁ with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [h₂ z] at hg₂p₁
      obtain ⟨u, hu⟩ := mem_wordCylinder_iff_exists_prependWord.mp hg₂p₁
      rw [prependWord_append] at hu
      have hzu : z = prependWord r u := prependWord_injective q₂ hu
      refine ⟨p₂ ++ r, q₁, ?_, fun y ↦ ?_⟩
      · rw [hzu, ← prependWord_append]
        exact prependWord_mem_wordCylinder (p₂ ++ r) u
      · change g₁ (g₂ (prependWord (p₂ ++ r) y)) = prependWord q₁ y
        rw [prependWord_append, h₂, ← prependWord_append, h₁]
    · refine ⟨p₂, q₁ ++ r, prependWord_mem_wordCylinder p₂ z, fun y ↦ ?_⟩
      change g₁ (g₂ (prependWord p₂ y)) = prependWord (q₁ ++ r) y
      rw [h₂, prependWord_append, h₁, ← prependWord_append]
  inv_mem' {g} hg x := by
    obtain ⟨p, q, hxp, h⟩ := hg (g.symm x)
    obtain ⟨z, hz⟩ := mem_wordCylinder_iff_exists_prependWord.mp hxp
    have hxq : x = prependWord q z := by
      calc
        x = g (g.symm x) := (g.apply_symm_apply x).symm
        _ = g (prependWord p z) := by rw [hz]
        _ = prependWord q z := h z
    refine ⟨q, p, hxq ▸ prependWord_mem_wordCylinder q z, fun y ↦ ?_⟩
    change g.symm (prependWord q y) = prependWord p y
    rw [← h y, g.symm_apply_apply]

/-- Explicit set-builder description of `PiNat.prefixSubgroup`. -/
theorem prefixSubgroup_def (α : Type*) [TopologicalSpace α] :
    (prefixSubgroup α : Set ((ℕ → α) ≃ₜ (ℕ → α))) =
      {g : (ℕ → α) ≃ₜ (ℕ → α) | ∀ x : ℕ → α, ∃ p q : List α,
        x ∈ wordCylinder p ∧ ∀ y : ℕ → α, g (prependWord p y) = prependWord q y} := by
  rfl

/-- Membership characterization for `PiNat.prefixSubgroup`. -/
@[simp, grind =]
theorem mem_prefixSubgroup_iff {α : Type*} [TopologicalSpace α]
    {g : (ℕ → α) ≃ₜ (ℕ → α)} :
    g ∈ prefixSubgroup α ↔ ∀ x : ℕ → α, ∃ p q : List α,
      x ∈ wordCylinder p ∧ ∀ y : ℕ → α, g (prependWord p y) = prependWord q y := by
  rfl

/-- Prefix-concatenation characterization of membership in `PiNat.prefixSubgroup`. -/
theorem mem_prefixSubgroup_iff_exists_prependWord {α : Type*} [TopologicalSpace α]
    {g : (ℕ → α) ≃ₜ (ℕ → α)} :
    g ∈ prefixSubgroup α ↔ ∀ x : ℕ → α, ∃ p q : List α,
      (∃ z : ℕ → α, x = prependWord p z) ∧
        ∀ y : ℕ → α, g (prependWord p y) = prependWord q y := by
  simp only [mem_prefixSubgroup_iff, mem_wordCylinder_iff_exists_prependWord]

/-- For every topological space `α`, the subgroup `PiNat.prefixSubgroup α` acts fully on `ℕ → α`. -/
theorem actsFully_prefixSubgroup (α : Type*) [TopologicalSpace α] :
    MulAction.ActsFully (prefixSubgroup α) (ℕ → α) := by
  rintro h ⟨C, hCopen, hCcov, hCloc⟩
  have hh : h ∈ prefixSubgroup α := by
    rw [mem_prefixSubgroup_iff]
    intro x
    obtain ⟨U, hUC, hxU⟩ := mem_sUnion.mp (hCcov ▸ mem_univ x)
    obtain ⟨g, hgU⟩ := hCloc U hUC
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp (hCopen U hUC) x hxU
    let N : ℕ := I.sup id + 1
    let v : List α := (res x N).reverse
    have hxv : x ∈ wordCylinder v := by
      rw [wordCylinder_reverse_res]; exact self_mem_cylinder x N
    have hvU : wordCylinder v ⊆ U := fun z hz ↦ hIu fun i hi ↦ by
      have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      rw [wordCylinder_reverse_res, mem_cylinder_iff] at hz
      exact hz i hiN ▸ (hu i hi).2
    obtain ⟨p, q, hxp, hgpq⟩ := mem_prefixSubgroup_iff.mp g.2 x
    rcases prefix_or_prefix_of_mem_wordCylinder hxv hxp with ⟨r, rfl⟩ | ⟨r, hpr⟩
    · refine ⟨v ++ r, q, hxp, fun y ↦ ?_⟩
      have hmem : prependWord (v ++ r) y ∈ U :=
        hvU ((List.prefix_append v r).wordCylinder_subset (prependWord_mem_wordCylinder _ y))
      exact (hgU hmem).symm.trans (hgpq y)
    · refine ⟨p ++ r, q ++ r, hpr ▸ hxv, fun y ↦ ?_⟩
      have hmem : prependWord (p ++ r) y ∈ U := hvU (hpr ▸ prependWord_mem_wordCylinder _ y)
      calc
        h (prependWord (p ++ r) y) = (g : (ℕ → α) ≃ₜ (ℕ → α)) (prependWord (p ++ r) y) :=
          (hgU hmem).symm
        _ = (g : (ℕ → α) ≃ₜ (ℕ → α)) (prependWord p (prependWord r y)) := by rw [prependWord_append]
        _ = prependWord q (prependWord r y) := hgpq (prependWord r y)
        _ = prependWord (q ++ r) y := (prependWord_append q r y).symm
  exact ⟨⟨h, hh⟩, fun _ ↦ rfl⟩

private lemma piCongrRight_notMem_prefixSubgroup {α : Type*} [TopologicalSpace α]
    (e : α ≃ₜ α) {a : α} (ha : e a ≠ a) :
    _root_.Homeomorph.piCongrRight (fun _ : ℕ ↦ e) ∉ prefixSubgroup α := by
  intro hmem
  obtain ⟨p, q, _, hpq⟩ := mem_prefixSubgroup_iff.mp hmem (fun _ ↦ a)
  have heval := congrFun (hpq (fun _ ↦ a)) (p.length + q.length)
  have hlhs : _root_.Homeomorph.piCongrRight (fun _ : ℕ ↦ e) (prependWord p (fun _ ↦ a))
      (p.length + q.length) = e a := by
    change e (prependWord p (fun _ ↦ a) (p.length + q.length)) = e a; simp
  have hrhs : prependWord q (fun _ ↦ a) (p.length + q.length) = a := by
    rw [Nat.add_comm, prependWord_apply_length_add]
  exact ha (hlhs ▸ hrhs ▸ heval.symm).symm

private lemma exists_prefixSubgroup_image_wordCylinder {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {ι : Type*} (w₁ w₂ : ι → List α)
    (hdj₁ : Pairwise (Disjoint on fun i ↦ wordCylinder (w₁ i)))
    (hdj₂ : Pairwise (Disjoint on fun i ↦ wordCylinder (w₂ i)))
    (hcov₁ : (⋃ i, wordCylinder (w₁ i)) = univ)
    (hcov₂ : (⋃ i, wordCylinder (w₂ i)) = univ) :
    ∃ g : prefixSubgroup α,
      ∀ i : ι, (g : (ℕ → α) ≃ₜ (ℕ → α)) '' wordCylinder (w₁ i) = wordCylinder (w₂ i) := by
  let e : ∀ i : ι, wordCylinder (w₁ i) ≃ₜ wordCylinder (w₂ i) := fun i ↦
    (wordCylinderHomeomorph (w₁ i)).trans (wordCylinderHomeomorph (w₂ i)).symm
  have he : _root_.Homeomorph.IsCompatibleCoverFamily e :=
    _root_.Homeomorph.isCompatibleCoverFamily_of_pairwise_disjoint e
      (fun _ _ h ↦ hdj₁ h) (fun _ _ h ↦ hdj₂ h)
  let g : (ℕ → α) ≃ₜ (ℕ → α) :=
    he.glueOpen (fun i ↦ isOpen_wordCylinder (w₁ i)) hcov₁
      (fun i ↦ isOpen_wordCylinder (w₂ i)) hcov₂
  have hg_apply : ∀ (i : ι) (y : ℕ → α), g (prependWord (w₁ i) y) = prependWord (w₂ i) y := by
    intro i y
    rw [he.glueOpen_apply_of_mem _ hcov₁ _ hcov₂ (prependWord_mem_wordCylinder (w₁ i) y)]
    have htail : wordCylinderHomeomorph (w₁ i)
        ⟨prependWord (w₁ i) y, prependWord_mem_wordCylinder (w₁ i) y⟩ = y :=
      funext fun n ↦ prependWord_apply_length_add (w₁ i) y n
    change ((wordCylinderHomeomorph (w₂ i)).symm
      (wordCylinderHomeomorph (w₁ i) ⟨prependWord (w₁ i) y,
        prependWord_mem_wordCylinder (w₁ i) y⟩) : ℕ → α) = prependWord (w₂ i) y
    rw [htail, wordCylinderHomeomorph_symm_apply]
  have hg_mem : g ∈ prefixSubgroup α := mem_prefixSubgroup_iff.mpr fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov₁ ▸ mem_univ x)
    exact ⟨w₁ i, w₂ i, hxi, hg_apply i⟩
  refine ⟨⟨g, hg_mem⟩, fun i ↦ ?_⟩
  change g '' wordCylinder (w₁ i) = wordCylinder (w₂ i)
  rw [← range_prependWord, ← range_prependWord, ← range_comp]
  exact congrArg range (funext (hg_apply i))

private lemma exists_finset_disjoint_wordCylinder_of_card {U : Set (ℕ → Bool)} (hU : IsClopen U)
    (hne : U.Nonempty) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ S : Finset (List Bool), S.card = m ∧
        (S : Set (List Bool)).PairwiseDisjoint wordCylinder ∧
        (⋃ w ∈ S, wordCylinder w) = U := by
  classical
  obtain ⟨k, S₀, hlen, hcov₀⟩ := exists_finset_wordCylinder_eq_of_isClopen hU
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hcov₀
    exact hne.ne_empty hcov₀.symm
  have hcard1 : 1 ≤ S₀.card := Finset.one_le_card.mpr hS₀_ne
  have hdj₀ : (S₀ : Set (List Bool)).PairwiseDisjoint wordCylinder := by
    intro w₁ hw₁ w₂ hw₂ hne_w
    change Disjoint (wordCylinder w₁) (wordCylinder w₂)
    rw [disjoint_wordCylinder_iff]
    rintro (hp | hp)
    · exact hne_w (hp.eq_of_length_le ((hlen w₁ hw₁).trans (hlen w₂ hw₂).symm).ge)
    · exact hne_w (hp.eq_of_length_le ((hlen w₂ hw₂).trans (hlen w₁ hw₁).symm).ge).symm
  refine ⟨S₀.card, hcard1, fun m hm ↦ ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact ⟨S₀, rfl, hdj₀, hcov₀⟩
  | succ m hm ih =>
    obtain ⟨S, hScard, hSdj, hScov⟩ := ih
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w₀, hw₀⟩ := hSne
    let wf : List Bool := w₀ ++ [false]
    let wt : List Bool := w₀ ++ [true]
    have hdj_ft : Disjoint (wordCylinder wf) (wordCylinder wt) := by
      rw [disjoint_wordCylinder_iff]
      rintro (hp | hp) <;>
        · have heq := hp.eq_of_length_le (by simp [wf, wt])
          simp [wf, wt] at heq
    have hunion_ft : wordCylinder wf ∪ wordCylinder wt = wordCylinder w₀ := by
      rw [← iUnion_wordCylinder_append_singleton w₀]
      ext x
      simp [wf, wt, Bool.exists_bool]
    have hdj_erase : ∀ u ∈ S.erase w₀, ∀ b : Bool,
        Disjoint (wordCylinder u) (wordCylinder (w₀ ++ [b])) := fun u hu b ↦
      (hSdj (Finset.mem_of_mem_erase hu) hw₀ (Finset.ne_of_mem_erase hu)).mono_right
        (List.prefix_append w₀ [b]).wordCylinder_subset
    have hwf_notMem : wf ∉ S.erase w₀ := fun hmem ↦
      (wordCylinder_nonempty wf).ne_empty ((hdj_erase wf hmem false).eq_bot_of_le le_rfl)
    have hwt_notMem : wt ∉ S.erase w₀ := fun hmem ↦
      (wordCylinder_nonempty wt).ne_empty ((hdj_erase wt hmem true).eq_bot_of_le le_rfl)
    have hwf_ne_wt : wf ≠ wt := fun h ↦ by simp [wf, wt] at h
    let S' : Finset (List Bool) := insert wf (insert wt (S.erase w₀))
    refine ⟨S', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hwf_ne_wt, hwf_notMem]),
        Finset.card_insert_of_notMem hwt_notMem, Finset.card_erase_of_mem hw₀, hScard]
      omega
    · intro u₁ hu₁ u₂ hu₂ hne_u
      simp only [S', Finset.coe_insert, mem_insert_iff, Finset.mem_coe] at hu₁ hu₂
      rcases hu₁ with rfl | rfl | hu₁ <;> rcases hu₂ with rfl | rfl | hu₂
      exacts [(hne_u rfl).elim, hdj_ft, (hdj_erase u₂ hu₂ false).symm, hdj_ft.symm,
        (hne_u rfl).elim, (hdj_erase u₂ hu₂ true).symm, hdj_erase u₁ hu₁ false,
        hdj_erase u₁ hu₁ true,
        hSdj (Finset.mem_of_mem_erase hu₁) (Finset.mem_of_mem_erase hu₂) hne_u]
    · rw [← hScov]; ext x; simp only [S', Finset.mem_insert, mem_iUnion, exists_prop]
      refine ⟨fun ⟨w, hw, hxw⟩ ↦ ?_, fun ⟨w, hwS, hxw⟩ ↦ ?_⟩
      · rcases hw with rfl | rfl | hw
        exacts [⟨w₀, hw₀, (List.prefix_append w₀ [false]).wordCylinder_subset hxw⟩,
          ⟨w₀, hw₀, (List.prefix_append w₀ [true]).wordCylinder_subset hxw⟩,
          ⟨w, Finset.mem_of_mem_erase hw, hxw⟩]
      · by_cases hww₀ : w = w₀
        · subst hww₀
          exact (hunion_ft.symm ▸ hxw).elim (fun hxf ↦ ⟨wf, Or.inl rfl, hxf⟩)
            fun hxt ↦ ⟨wt, Or.inr (Or.inl rfl), hxt⟩
        · exact ⟨w, Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hww₀, hwS⟩)), hxw⟩

end PiNat

namespace Homeomorph

/-- The prefix-replacement subgroup `PiNat.prefixSubgroup Bool` of the homeomorphism group of Cantor
space `ℕ → Bool` (isomorphic to Thompson's group $V$). -/
def cantorPrefixSubgroup : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
  PiNat.prefixSubgroup Bool

/-- Definitional identification of `Homeomorph.cantorPrefixSubgroup` with
`PiNat.prefixSubgroup Bool`. -/
theorem cantorPrefixSubgroup_def : cantorPrefixSubgroup = PiNat.prefixSubgroup Bool := by rfl

/-- Membership characterization for `Homeomorph.cantorPrefixSubgroup`. -/
@[simp, grind =]
theorem mem_cantorPrefixSubgroup_iff {g : (ℕ → Bool) ≃ₜ (ℕ → Bool)} :
    g ∈ cantorPrefixSubgroup ↔
      ∀ x : ℕ → Bool, ∃ p q : List Bool,
        x ∈ PiNat.wordCylinder p ∧
          ∀ y : ℕ → Bool, g (PiNat.prependWord p y) = PiNat.prependWord q y := by
  rfl

/-- `Homeomorph.cantorPrefixSubgroup` is a proper subgroup of `(ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
theorem cantorPrefixSubgroup_ne_top : cantorPrefixSubgroup ≠ ⊤ := by
  intro htop
  have hmem : _root_.Homeomorph.piCongrRight
      (fun _ : ℕ ↦ (Equiv.swap false true).toHomeomorphOfDiscrete) ∈ cantorPrefixSubgroup :=
    htop ▸ Subgroup.mem_top _
  exact PiNat.piCongrRight_notMem_prefixSubgroup (a := false)
    (Equiv.swap false true).toHomeomorphOfDiscrete (by decide) hmem

private lemma exists_prefixSubgroup_image_slice {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {n : ℕ} {κ : Type*} {P Q : Fin n → _root_.Set (ℕ → α)}
    (hPdj : Pairwise (Disjoint on P)) (hQdj : Pairwise (Disjoint on Q))
    (hPcov : (⋃ i, P i) = univ) (hQcov : (⋃ i, Q i) = univ)
    (u v : Fin n → κ → List α)
    (hu_dj : ∀ i, Pairwise (Disjoint on fun k ↦ PiNat.wordCylinder (u i k)))
    (hv_dj : ∀ i, Pairwise (Disjoint on fun k ↦ PiNat.wordCylinder (v i k)))
    (hu_cov : ∀ i, (⋃ k, PiNat.wordCylinder (u i k)) = P i)
    (hv_cov : ∀ i, (⋃ k, PiNat.wordCylinder (v i k)) = Q i) :
    ∃ g : PiNat.prefixSubgroup α,
      ∀ i : Fin n, (g • ·) '' P i = Q i := by
  let w₁ : Fin n × κ → List α := fun p ↦ u p.1 p.2
  let w₂ : Fin n × κ → List α := fun p ↦ v p.1 p.2
  have hdj₁ : Pairwise (Disjoint on fun p ↦ PiNat.wordCylinder (w₁ p)) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi; exact hu_dj i₁ fun hk ↦ hne (congrArg (Prod.mk i₁) hk)
    · exact (hPdj hi).mono
        (hu_cov i₁ ▸ subset_iUnion (fun k ↦ PiNat.wordCylinder (u i₁ k)) k₁)
        (hu_cov i₂ ▸ subset_iUnion (fun k ↦ PiNat.wordCylinder (u i₂ k)) k₂)
  have hdj₂ : Pairwise (Disjoint on fun p ↦ PiNat.wordCylinder (w₂ p)) := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi; exact hv_dj i₁ fun hk ↦ hne (congrArg (Prod.mk i₁) hk)
    · exact (hQdj hi).mono
        (hv_cov i₁ ▸ subset_iUnion (fun k ↦ PiNat.wordCylinder (v i₁ k)) k₁)
        (hv_cov i₂ ▸ subset_iUnion (fun k ↦ PiNat.wordCylinder (v i₂ k)) k₂)
  have hcov₁ : (⋃ p : Fin n × κ, PiNat.wordCylinder (w₁ p)) = univ := by
    rw [← hPcov]; ext x; simp [w₁, ← hu_cov, Prod.exists]
  have hcov₂ : (⋃ p : Fin n × κ, PiNat.wordCylinder (w₂ p)) = univ := by
    rw [← hQcov]; ext x; simp [w₂, ← hv_cov, Prod.exists]
  obtain ⟨g, hg⟩ := PiNat.exists_prefixSubgroup_image_wordCylinder w₁ w₂ hdj₁ hdj₂ hcov₁ hcov₂
  refine ⟨g, fun i ↦ ?_⟩
  change (g : (ℕ → α) ≃ₜ (ℕ → α)) '' P i = Q i
  rw [← hu_cov i, ← hv_cov i, image_iUnion]
  exact iUnion_congr fun k ↦ hg (i, k)

/-- `Homeomorph.cantorPrefixSubgroup` fully emulates `(ℕ → Bool) ≃ₜ (ℕ → Bool)` on Cantor space
`ℕ → Bool`. -/
theorem fullyEmulatesHomeo_cantorPrefixSubgroup :
    MulAction.FullyEmulatesHomeo cantorPrefixSubgroup (ℕ → Bool) := by
  refine ⟨MulAction.emulatesHomeo_iff_fin.mpr fun n P Q hPdj hQdj hPcov hQcov hPM hQM ↦ ?_,
    PiNat.actsFully_prefixSubgroup Bool⟩
  classical
  choose p₀ _ hp₀S using fun i : Fin n ↦
    PiNat.exists_finset_disjoint_wordCylinder_of_card (hPM i).isClopen (hPM i).nonempty_of_nonempty
  choose q₀ _ hq₀S using fun i : Fin n ↦
    PiNat.exists_finset_disjoint_wordCylinder_of_card (hQM i).isClopen (hQM i).nonempty_of_nonempty
  let M : ℕ := max 1 (max (Finset.univ.sup p₀) (Finset.univ.sup q₀))
  have hpM : ∀ i : Fin n, p₀ i ≤ M := fun i ↦
    (Finset.le_sup (f := p₀) (Finset.mem_univ i)).trans
      ((le_max_left _ _).trans (le_max_right 1 _))
  have hqM : ∀ i : Fin n, q₀ i ≤ M := fun i ↦
    (Finset.le_sup (f := q₀) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right 1 _))
  choose SP hSPcard hSPdj hSPcov using fun i ↦ hp₀S i M (hpM i)
  choose SQ hSQcard hSQdj hSQcov using fun i ↦ hq₀S i M (hqM i)
  let eP : ∀ i : Fin n, Fin M ≃ ↥(SP i) := fun i ↦
    (Fin.castOrderIso (hSPcard i).symm).toEquiv.trans (SP i).equivFin.symm
  let eQ : ∀ i : Fin n, Fin M ≃ ↥(SQ i) := fun i ↦
    (Fin.castOrderIso (hSQcard i).symm).toEquiv.trans (SQ i).equivFin.symm
  refine exists_prefixSubgroup_image_slice hPdj hQdj hPcov hQcov
    (fun i j ↦ (eP i j).1) (fun i j ↦ (eQ i j).1)
    (fun i _ _ hj ↦ hSPdj i (eP i _).2 (eP i _).2 fun h ↦ hj ((eP i).injective (Subtype.ext h)))
    (fun i _ _ hj ↦ hSQdj i (eQ i _).2 (eQ i _).2 fun h ↦ hj ((eQ i).injective (Subtype.ext h)))
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [← hSPcov i]; ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hxj⟩ ↦ ⟨(eP i j).1, (eP i j).2, hxj⟩,
      fun ⟨w, hw, hxw⟩ ↦ ⟨(eP i).symm ⟨w, hw⟩, by simpa using hxw⟩⟩
  · rw [← hSQcov i]; ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hxj⟩ ↦ ⟨(eQ i j).1, (eQ i j).2, hxj⟩,
      fun ⟨w, hw, hxw⟩ ↦ ⟨(eQ i).symm ⟨w, hw⟩, by simpa using hxw⟩⟩

/-- The prefix-replacement subgroup `PiNat.prefixSubgroup ℕ` of the homeomorphism group of Baire
space `ℕ → ℕ`. -/
def bairePrefixSubgroup : Subgroup ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) :=
  PiNat.prefixSubgroup ℕ

/-- Definitional identification of `Homeomorph.bairePrefixSubgroup` with
`PiNat.prefixSubgroup ℕ`. -/
theorem bairePrefixSubgroup_def : bairePrefixSubgroup = PiNat.prefixSubgroup ℕ := by rfl

/-- Membership characterization for `Homeomorph.bairePrefixSubgroup`. -/
@[simp, grind =]
theorem mem_bairePrefixSubgroup_iff {g : (ℕ → ℕ) ≃ₜ (ℕ → ℕ)} :
    g ∈ bairePrefixSubgroup ↔
      ∀ x : ℕ → ℕ, ∃ p q : List ℕ,
        x ∈ PiNat.wordCylinder p ∧
          ∀ y : ℕ → ℕ, g (PiNat.prependWord p y) = PiNat.prependWord q y := by
  rfl

/-- `Homeomorph.bairePrefixSubgroup` is a proper subgroup of `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)`. -/
theorem bairePrefixSubgroup_ne_top : bairePrefixSubgroup ≠ ⊤ := by
  intro htop
  have hmem : _root_.Homeomorph.piCongrRight
      (fun _ : ℕ ↦ (Equiv.swap (0 : ℕ) 1).toHomeomorphOfDiscrete) ∈ bairePrefixSubgroup :=
    htop ▸ Subgroup.mem_top _
  exact PiNat.piCongrRight_notMem_prefixSubgroup (a := (0 : ℕ))
    (Equiv.swap (0 : ℕ) 1).toHomeomorphOfDiscrete (by decide) hmem

/-- `Homeomorph.bairePrefixSubgroup` fully emulates `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` on Baire space
`ℕ → ℕ`. -/
theorem fullyEmulatesHomeo_bairePrefixSubgroup :
    MulAction.FullyEmulatesHomeo bairePrefixSubgroup (ℕ → ℕ) := by
  refine ⟨MulAction.emulatesHomeo_iff_fin.mpr fun n P Q hPdj hQdj hPcov hQcov hPM hQM ↦ ?_,
    PiNat.actsFully_prefixSubgroup ℕ⟩
  choose u hu_dj hu_cov using fun i : Fin n ↦
    PiNat.exists_nat_wordCylinder_partition_of_isOpen (hPM i).isClopen.isOpen
      (hPM i).nonempty_of_nonempty
  choose v hv_dj hv_cov using fun i : Fin n ↦
    PiNat.exists_nat_wordCylinder_partition_of_isOpen (hQM i).isClopen.isOpen
      (hQM i).nonempty_of_nonempty
  exact exists_prefixSubgroup_image_slice hPdj hQdj hPcov hQcov u v hu_dj hv_dj hu_cov hv_cov

/-- The prefix-replacement subgroup `Homeomorph.bairePrefixSubgroup` on Baire space has precisely
`2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_bairePrefixSubgroup :
    #{M : Subgroup bairePrefixSubgroup | IsCoatom M} = 2 ^ Cardinal.continuum :=
  card_maximalSubgroups_subgroup_of_secondCountable PiNat.isKappaHomeoclastic_aleph0_baire
    fullyEmulatesHomeo_bairePrefixSubgroup

/-! ### 2. Local Order-Isomorphism Subgroup on `ℚ` (`Homeomorph`) -/

/-- The subgroup of `ℚ ≃ₜ ℚ` consisting of homeomorphisms that are locally order-preserving around
every rational point `q : ℚ`. -/
def ratLocalOrderIsoSubgroup : Subgroup (ℚ ≃ₜ ℚ) where
  carrier := {g : ℚ ≃ₜ ℚ | ∀ q : ℚ, ∃ U ∈ 𝓝 q, ∀ ⦃x y : ℚ⦄, x ∈ U → y ∈ U → (x ≤ y ↔ g x ≤ g y)}
  one_mem' _ := ⟨univ, Filter.univ_mem, fun _ _ _ _ ↦ Iff.rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ q := by
    obtain ⟨U₂, hU₂, h₂⟩ := hg₂ q
    obtain ⟨U₁, hU₁, h₁⟩ := hg₁ (g₂ q)
    refine ⟨U₂ ∩ g₂ ⁻¹' U₁, Filter.inter_mem hU₂ (g₂.continuous.continuousAt.preimage_mem_nhds hU₁),
      fun _ _ hx hy ↦ (h₂ hx.1 hy.1).trans (h₁ hx.2 hy.2)⟩
  inv_mem' {g} hg q := by
    obtain ⟨V, hV, h⟩ := hg (g.symm q)
    refine ⟨g.symm ⁻¹' V, g.symm.continuous.continuousAt.preimage_mem_nhds hV,
      fun x y hx hy ↦ ?_⟩
    change x ≤ y ↔ g.symm x ≤ g.symm y
    have hxy := h hx hy
    rwa [g.apply_symm_apply, g.apply_symm_apply, iff_comm] at hxy

/-- Explicit set-builder description of `Homeomorph.ratLocalOrderIsoSubgroup`. -/
theorem ratLocalOrderIsoSubgroup_def :
    (ratLocalOrderIsoSubgroup : _root_.Set (ℚ ≃ₜ ℚ)) =
      {g : ℚ ≃ₜ ℚ | ∀ q : ℚ, ∃ U ∈ 𝓝 q, ∀ ⦃x y : ℚ⦄, x ∈ U → y ∈ U → (x ≤ y ↔ g x ≤ g y)} := by
  rfl

/-- Membership characterization for `Homeomorph.ratLocalOrderIsoSubgroup`. -/
@[simp, grind =]
theorem mem_ratLocalOrderIsoSubgroup_iff {g : ℚ ≃ₜ ℚ} :
    g ∈ ratLocalOrderIsoSubgroup ↔
      ∀ q : ℚ, ∃ U ∈ 𝓝 q, ∀ ⦃x y : ℚ⦄, x ∈ U → y ∈ U → (x ≤ y ↔ g x ≤ g y) := by
  rfl

/-- A homeomorphism `g : ℚ ≃ₜ ℚ` belongs to `Homeomorph.ratLocalOrderIsoSubgroup` if and only if
every point `q : ℚ` has a neighborhood `U` on which `g` is strictly monotone. -/
theorem mem_ratLocalOrderIsoSubgroup_iff_strictMonoOn {g : ℚ ≃ₜ ℚ} :
    g ∈ ratLocalOrderIsoSubgroup ↔ ∀ q : ℚ, ∃ U ∈ 𝓝 q, StrictMonoOn g U := by
  rw [mem_ratLocalOrderIsoSubgroup_iff]
  refine forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x hx y hy hxy ↦ lt_of_le_of_ne ((h hx hy).mp hxy.le)
      (fun heq ↦ hxy.ne (g.injective heq)),
    fun h _ _ hx hy ↦ (h.le_iff_le hx hy).symm⟩

/-- A homeomorphism `g : ℚ ≃ₜ ℚ` belongs to `Homeomorph.ratLocalOrderIsoSubgroup` if and only if
every point `q : ℚ` has a neighborhood `U` such that the restriction of `g` to `U` is an order
isomorphism `U ≃o ↥(g '' U)`. -/
theorem mem_ratLocalOrderIsoSubgroup_iff_orderIso {g : ℚ ≃ₜ ℚ} :
    g ∈ ratLocalOrderIsoSubgroup ↔
      ∀ q : ℚ, ∃ U ∈ 𝓝 q, ∃ e : U ≃o ↥(g '' U), ∀ x : U, (e x : ℚ) = g x := by
  rw [mem_ratLocalOrderIsoSubgroup_iff]
  refine forall_congr' fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨{ toEquiv := g.toEquiv.image U
                     map_rel_iff' := fun {x y} ↦ (h x.2 y.2).symm }, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨e, he⟩ x y hx hy
  change (⟨x, hx⟩ : U) ≤ ⟨y, hy⟩ ↔ g x ≤ g y
  rw [← e.map_rel_iff, ← Subtype.coe_le_coe, he ⟨x, hx⟩, he ⟨y, hy⟩]

/-- `Homeomorph.ratLocalOrderIsoSubgroup` is a proper subgroup of `ℚ ≃ₜ ℚ`, witnessed by the
order-reversing negation homeomorphism `q ↦ -q`. -/
theorem ratLocalOrderIsoSubgroup_ne_top : ratLocalOrderIsoSubgroup ≠ ⊤ := by
  intro htop
  have hmem : Homeomorph.neg ℚ ∈ ratLocalOrderIsoSubgroup := htop ▸ Subgroup.mem_top _
  obtain ⟨U, hU, hord⟩ := mem_ratLocalOrderIsoSubgroup_iff.mp hmem 0
  have h0U : (0 : ℚ) ∈ U := mem_of_mem_nhds hU
  obtain ⟨_, u, ⟨_, h0u⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hu2_mem : u / 2 ∈ U := hsub ⟨by linarith, by linarith⟩
  have hle : -(0 : ℚ) ≤ -(u / 2) := (hord h0U hu2_mem).mp (by linarith)
  linarith

/-- `Homeomorph.ratLocalOrderIsoSubgroup` fully emulates `ℚ ≃ₜ ℚ` on `ℚ`. -/
theorem fullyEmulatesHomeo_ratLocalOrderIsoSubgroup :
    MulAction.FullyEmulatesHomeo ratLocalOrderIsoSubgroup ℚ := by
  refine ⟨MulAction.emulatesHomeo_iff_fin.mpr fun n P Q hPdj hQdj hPcov hQcov hPM hQM ↦ ?_, ?_⟩
  · have _ : ∀ i : Fin n, OrderTopology (P i) :=
      fun i ↦ Rat.orderTopology_subtype_of_isOpen (hPM i).isClopen.isOpen
    have _ : ∀ i : Fin n, OrderTopology (Q i) :=
      fun i ↦ Rat.orderTopology_subtype_of_isOpen (hQM i).isClopen.isOpen
    let f : ∀ i : Fin n, P i ≃o Q i := fun i ↦
      (Classical.choice (Rat.nonempty_orderIso_of_isOpen (hPM i).isClopen.isOpen
        (hPM i).nonempty_of_nonempty)).trans
        (Classical.choice (Rat.nonempty_orderIso_of_isOpen (hQM i).isClopen.isOpen
          (hQM i).nonempty_of_nonempty)).symm
    let e : ∀ i : Fin n, P i ≃ₜ Q i := fun i ↦ (f i).toHomeomorph
    have he : _root_.Homeomorph.IsCompatibleCoverFamily e :=
      _root_.Homeomorph.isCompatibleCoverFamily_of_pairwise_disjoint e
        (fun _ _ h ↦ hPdj h) (fun _ _ h ↦ hQdj h)
    let H : ℚ ≃ₜ ℚ := he.glueOpen (fun i ↦ (hPM i).isClopen.isOpen) hPcov
      (fun i ↦ (hQM i).isClopen.isOpen) hQcov
    have hHmem : H ∈ ratLocalOrderIsoSubgroup := by
      rw [mem_ratLocalOrderIsoSubgroup_iff]
      intro q
      obtain ⟨i, hqi⟩ := mem_iUnion.mp (hPcov ▸ mem_univ q)
      refine ⟨P i, (hPM i).isClopen.isOpen.mem_nhds hqi, fun x y hx hy ↦ ?_⟩
      rw [he.glueOpen_apply_of_mem _ hPcov _ hQcov hx,
        he.glueOpen_apply_of_mem _ hPcov _ hQcov hy]
      change (⟨x, hx⟩ : P i) ≤ ⟨y, hy⟩ ↔ (f i ⟨x, hx⟩ : ℚ) ≤ (f i ⟨y, hy⟩ : ℚ)
      rw [← (f i).map_rel_iff]
      rfl
    refine ⟨⟨H, hHmem⟩, fun i ↦ ?_⟩
    ext y
    simp only [Subgroup.smul_def, _root_.Homeomorph.smul_def, mem_image]
    refine ⟨fun ⟨x, hxP, hxEq⟩ ↦ ?_, fun hyQ ↦ ?_⟩
    · rw [← hxEq, he.glueOpen_apply_of_mem _ hPcov _ hQcov hxP]
      exact (e i ⟨x, hxP⟩).2
    · refine ⟨((e i).symm ⟨y, hyQ⟩ : ℚ), ((e i).symm ⟨y, hyQ⟩).2, ?_⟩
      rw [he.glueOpen_apply_of_mem _ hPcov _ hQcov ((e i).symm ⟨y, hyQ⟩).2]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyQ⟩)
  · rintro h ⟨C, hCopen, hCcov, hCloc⟩
    have hh : h ∈ ratLocalOrderIsoSubgroup := by
      rw [mem_ratLocalOrderIsoSubgroup_iff]
      intro q
      obtain ⟨V, hVC, hqV⟩ := mem_sUnion.mp (hCcov ▸ mem_univ q)
      obtain ⟨g, hgV⟩ := hCloc V hVC
      obtain ⟨W, hW, hgW⟩ := mem_ratLocalOrderIsoSubgroup_iff.mp g.2 q
      refine ⟨V ∩ W, Filter.inter_mem ((hCopen V hVC).mem_nhds hqV) hW, fun x y hx hy ↦ ?_⟩
      have hxEq : (g : ℚ ≃ₜ ℚ) x = h x := hgV hx.1
      have hyEq : (g : ℚ ≃ₜ ℚ) y = h y := hgV hy.1
      rw [← hxEq, ← hyEq]
      exact hgW hx.2 hy.2
    exact ⟨⟨h, hh⟩, fun _ ↦ rfl⟩

/-- The local order-isomorphism subgroup `Homeomorph.ratLocalOrderIsoSubgroup` on `ℚ` has precisely
`2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_ratLocalOrderIsoSubgroup :
    #{M : Subgroup ratLocalOrderIsoSubgroup | IsCoatom M} = 2 ^ Cardinal.continuum :=
  card_maximalSubgroups_subgroup_of_secondCountable Rat.isKappaHomeoclastic_aleph0
    fullyEmulatesHomeo_ratLocalOrderIsoSubgroup

/-! ### 3. Exact `2 ^ 𝔠` Maximal Subgroup Counts across Concrete Spaces -/

/-- Because `ℕ` carries the discrete topology, the homeomorphism group `ℕ ≃ₜ ℕ` is canonically
isomorphic as a group to the symmetric group `Equiv.Perm ℕ`. -/
def natHomeomorphMulEquivPerm : (ℕ ≃ₜ ℕ) ≃* Equiv.Perm ℕ where
  toFun f := f.toEquiv
  invFun σ := σ.toHomeomorphOfDiscrete
  left_inv _ := _root_.Homeomorph.ext fun _ ↦ rfl
  right_inv _ := Equiv.ext fun _ ↦ rfl
  map_mul' _ _ := rfl

/-- Forward evaluation of `Homeomorph.natHomeomorphMulEquivPerm`. -/
@[simp, grind =]
theorem natHomeomorphMulEquivPerm_apply (f : ℕ ≃ₜ ℕ) :
    natHomeomorphMulEquivPerm f = f.toEquiv := by rfl

/-- Inverse evaluation of `Homeomorph.natHomeomorphMulEquivPerm`. -/
@[simp, grind =]
theorem natHomeomorphMulEquivPerm_symm_apply (σ : Equiv.Perm ℕ) :
    natHomeomorphMulEquivPerm.symm σ = σ.toHomeomorphOfDiscrete := by rfl

/-- The homeomorphism group `ℕ ≃ₜ ℕ` has precisely `2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_nat :
    #{M : Subgroup (ℕ ≃ₜ ℕ) | IsCoatom M} = 2 ^ Cardinal.continuum :=
  card_maximalSubgroups_homeomorph_of_secondCountable
    (Cardinal.mk_nat ▸ isKappaHomeoclastic_of_discreteTopology ℕ)

end Homeomorph

namespace Equiv.Perm

/-- The symmetric group `Equiv.Perm ℕ` has precisely `2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_nat :
    #{M : Subgroup (Equiv.Perm ℕ) | IsCoatom M} = 2 ^ Cardinal.continuum :=
  (card_maximalSubgroups_congr Homeomorph.natHomeomorphMulEquivPerm).symm.trans
    Homeomorph.card_maximalSubgroups_nat

end Equiv.Perm

namespace Homeomorph

/-- The homeomorphism group `ℚ ≃ₜ ℚ` of the rational numbers has precisely
`2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_rat :
    #{M : Subgroup (ℚ ≃ₜ ℚ) | IsCoatom M} = 2 ^ Cardinal.continuum :=
  card_maximalSubgroups_homeomorph_of_secondCountable Rat.isKappaHomeoclastic_aleph0

/-- The homeomorphism group `(ℕ → ℕ) ≃ₜ (ℕ → ℕ)` of Baire space has precisely
`2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_baire :
    #{M : Subgroup ((ℕ → ℕ) ≃ₜ (ℕ → ℕ)) | IsCoatom M} = 2 ^ Cardinal.continuum :=
  card_maximalSubgroups_homeomorph_of_secondCountable PiNat.isKappaHomeoclastic_aleph0_baire

/-- The homeomorphism group `(ℕ × (ℕ → Bool)) ≃ₜ (ℕ × (ℕ → Bool))` has precisely
`2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_nat_prod_cantor :
    #{M : Subgroup ((ℕ × (ℕ → Bool)) ≃ₜ (ℕ × (ℕ → Bool))) | IsCoatom M} =
      2 ^ Cardinal.continuum :=
  card_maximalSubgroups_homeomorph_of_secondCountable
    PiNat.isKappaHomeoclastic_aleph0_nat_prod_cantor

/-- The homeomorphism group of the ordinal space `Set.Iio (Ordinal.omega0.{0} ^ 2)` equipped with
its order topology has precisely `2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_iio_omega0_sq :
    #{M : Subgroup (_root_.Set.Iio (Ordinal.omega0.{0} ^ 2) ≃ₜ
      _root_.Set.Iio (Ordinal.omega0.{0} ^ 2)) | IsCoatom M} = 2 ^ Cardinal.continuum := by
  obtain ⟨e⟩ := Ordinal.nonempty_iio_omega0_sq_homeomorph_nat_prod_harmonic.{0}
  have _ : SecondCountableTopology (_root_.Set.Iio (Ordinal.omega0.{0} ^ 2)) :=
    secondCountableTopology_of_homeomorph e
  exact card_maximalSubgroups_homeomorph_of_secondCountable
    Ordinal.isKappaHomeoclastic_aleph0_iio_omega0_sq

/-- The homeomorphism group of the Sorgenfrey line `TopologicalSpace.SorgenfreyLine` has precisely
`2 ^ Cardinal.continuum` maximal subgroups, combining the $\aleph_0$-homeoclastic lower bound with
separability and the Hausdorff separation property. -/
theorem card_maximalSubgroups_sorgenfreyLine :
    #{M : Subgroup (SorgenfreyLine ≃ₜ SorgenfreyLine) | IsCoatom M} =
      2 ^ Cardinal.continuum := by
  apply le_antisymm
  · obtain ⟨D, hDcnt, hDdense⟩ := exists_countable_dense SorgenfreyLine
    have hD_le : #D ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hDcnt
    have hS_eq : #SorgenfreyLine = 2 ^ (ℵ₀ : Cardinal.{0}) := by
      rw [Cardinal.mk_congr SorgenfreyLine.equivReal, Cardinal.mk_real, Cardinal.two_power_aleph0]
    let res : (SorgenfreyLine ≃ₜ SorgenfreyLine) → (D → SorgenfreyLine) := fun h d ↦ h d.1
    have hres : Injective res := fun h₁ h₂ heq ↦ _root_.Homeomorph.ext fun x ↦ by
      have heq_on : _root_.Set.EqOn h₁ h₂ D := fun d hd ↦ congrFun heq ⟨d, hd⟩
      have hclosed : IsClosed {z : SorgenfreyLine | h₁ z = h₂ z} :=
        isClosed_eq h₁.continuous h₂.continuous
      exact (hDdense.closure_eq ▸ closure_minimal heq_on hclosed) (mem_univ x)
    have h2ne : (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) ≠ 0 :=
      Cardinal.power_ne_zero ℵ₀ two_ne_zero
    have hG_le : #(SorgenfreyLine ≃ₜ SorgenfreyLine) ≤ Cardinal.continuum := by
      calc
        #(SorgenfreyLine ≃ₜ SorgenfreyLine) ≤ #(D → SorgenfreyLine) :=
          Cardinal.mk_le_of_injective hres
        _ = #SorgenfreyLine ^ #D := by
          simpa only [Cardinal.lift_id] using Cardinal.mk_arrow D SorgenfreyLine
        _ = (2 ^ (ℵ₀ : Cardinal.{0})) ^ #D := by rw [hS_eq]
        _ ≤ (2 ^ (ℵ₀ : Cardinal.{0})) ^ (ℵ₀ : Cardinal.{0}) :=
          Cardinal.power_le_power_left h2ne hD_le
        _ = 2 ^ ((ℵ₀ : Cardinal.{0}) * ℵ₀) := (Cardinal.power_mul).symm
        _ = 2 ^ (ℵ₀ : Cardinal.{0}) := by rw [Cardinal.mul_eq_self le_rfl]
        _ = Cardinal.continuum := Cardinal.two_power_aleph0
    calc
      #{M : Subgroup (SorgenfreyLine ≃ₜ SorgenfreyLine) | IsCoatom M}
        ≤ #(Subgroup (SorgenfreyLine ≃ₜ SorgenfreyLine)) := Cardinal.mk_subtype_le _
      _ ≤ #(_root_.Set (SorgenfreyLine ≃ₜ SorgenfreyLine)) :=
        Cardinal.mk_le_of_injective SetLike.coe_injective
      _ = 2 ^ #(SorgenfreyLine ≃ₜ SorgenfreyLine) := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.continuum := Cardinal.power_le_power_left two_ne_zero hG_le
  · rw [← Cardinal.two_power_aleph0]
    exact two_pow_two_pow_le_card_maximalSubgroups SorgenfreyLine.isKappaHomeoclastic_aleph0

/-! ### 4. Cantor Space Point Stabilizers and Two-Step Generation -/

section CantorPointStabilizers

private def cantorXorHomeomorph (a : ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := bne (x n) (a n)
  invFun x n := bne (x n) (a n)
  left_inv x := by ext n; dsimp only; cases x n <;> cases a n <;> rfl
  right_inv x := by ext n; dsimp only; cases x n <;> cases a n <;> rfl
  continuous_toFun := continuous_pi fun _ ↦ by fun_prop
  continuous_invFun := continuous_pi fun _ ↦ by fun_prop

private noncomputable def cantorPairToZeroOneHomeomorph {a b : ℕ → Bool} (hab : a ≠ b) :
    {f : (ℕ → Bool) ≃ₜ (ℕ → Bool) // f a = (fun _ ↦ false) ∧ f b = (fun _ ↦ true)} := by
  let d : ℕ → Bool := cantorXorHomeomorph a b
  have hd_ne : d ≠ (fun _ ↦ false) := fun h0 ↦ hab <| funext fun n ↦ by
    have hn : bne (b n) (a n) = false := congrFun h0 n
    cases ha : a n <;> cases hb : b n <;> simp_all
  have hex : ∃ k : ℕ, d k = true := by
    by_contra hall; push Not at hall
    exact hd_ne (funext fun n ↦ by cases hdn : d n <;> [rfl; exact (hall n hdn).elim])
  let k₀ : ℕ := hex.choose
  have hk₀ : d k₀ = true := hex.choose_spec
  let ψFun : (ℕ → Bool) → (ℕ → Bool) := fun z n ↦ bne (z n) (z k₀ && !d n)
  have hψ_invol : Involutive ψFun := fun z ↦ by
    have hzk₀ : ψFun z k₀ = z k₀ := by simp only [ψFun, hk₀]; cases z k₀ <;> rfl
    ext n; simp only [ψFun, hzk₀]; cases z n <;> cases z k₀ <;> cases d n <;> rfl
  have hψ_cont : Continuous ψFun := continuous_pi fun _ ↦ by dsimp only [ψFun]; fun_prop
  let ψ : (ℕ → Bool) ≃ₜ (ℕ → Bool) :=
    ⟨⟨ψFun, ψFun, hψ_invol, hψ_invol⟩, hψ_cont, hψ_cont⟩
  refine ⟨(cantorXorHomeomorph a).trans ψ, ?_, ?_⟩
  · ext n
    have ha0 : cantorXorHomeomorph a a = (fun _ ↦ false) :=
      funext fun m ↦ by change bne (a m) (a m) = false; cases a m <;> rfl
    change ψFun (cantorXorHomeomorph a a) n = false
    rw [ha0]; rfl
  · ext n
    change ψFun d n = true
    simp only [ψFun, hk₀]; cases d n <;> rfl

private lemma isNTransitive_two_cantor :
    Equiv.Perm.IsNTransitive (toPermHom (ℕ → Bool)).range 2 := by
  rw [Equiv.Perm.isNTransitive_def]
  intro u v hu hv
  obtain ⟨fu, hfu0, hfu1⟩ := cantorPairToZeroOneHomeomorph (hu.ne (by decide : (0 : Fin 2) ≠ 1))
  obtain ⟨fv, hfv0, hfv1⟩ := cantorPairToZeroOneHomeomorph (hv.ne (by decide : (0 : Fin 2) ≠ 1))
  let f : (ℕ → Bool) ≃ₜ (ℕ → Bool) := fu.trans fv.symm
  refine ⟨toPermHom (ℕ → Bool) f, ⟨f, rfl⟩, fun i ↦ ?_⟩
  fin_cases i
  · simp [f, hfu0, ← hfv0]
  · simp [f, hfu1, ← hfv1]

/-- For every point `x` in Cantor space `ℕ → Bool`, the point stabilizer
`MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x` is a maximal subgroup of
`(ℕ → Bool) ≃ₜ (ℕ → Bool)`. -/
theorem isCoatom_stabilizer_cantor (x : ℕ → Bool) :
    IsCoatom (_root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x) :=
  isCoatom_stabilizer_of_isNTransitive_two isNTransitive_two_cantor x

/-- The homeomorphism group `(ℕ → Bool) ≃ₜ (ℕ → Bool)` of Cantor space possesses at least
`Cardinal.continuum` maximal subgroups, witnessed by its point stabilizers. -/
theorem continuum_le_card_maximalSubgroups_cantor :
    Cardinal.continuum ≤ #{M : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) | IsCoatom M} := by
  let ι : (ℕ → Bool) → {M : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) | IsCoatom M} := fun x ↦
    ⟨_root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x, isCoatom_stabilizer_cantor x⟩
  have hι : Injective ι := by
    intro x y hEq
    by_contra hxy
    have hstab : _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x =
        _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) y := congrArg Subtype.val hEq
    let z : ℕ → Bool := fun n ↦ if n = 0 then !x 0 else !y n
    have hzx : z ≠ x := fun h ↦ by have h0 := congrFun h 0; simp [z] at h0
    have hzy : z ≠ y := fun h ↦ by have h1 := congrFun h 1; simp [z] at h1
    have h2 : ∀ {a b c d : ℕ → Bool}, a ≠ b → c ≠ d →
        ∃ g : (toPermHom (ℕ → Bool)).range, g • a = c ∧ g • b = d :=
      _root_.MulAction.is_two_pretransitive_iff.mp
        (Equiv.Perm.isNTransitive_iff_isMultiplyPretransitive.mp isNTransitive_two_cantor)
    obtain ⟨⟨g, f, hgf⟩, hfx, hfy⟩ := h2 hxy hzx.symm
    simp only [Subgroup.smul_def, _root_.Equiv.Perm.smul_def, ← hgf, toPermHom_apply] at hfx hfy
    have hf_mem : f ∈ _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) y :=
      hstab ▸ _root_.MulAction.mem_stabilizer_iff.mpr hfx
    exact hzy ((_root_.MulAction.mem_stabilizer_iff.mp hf_mem).symm.trans hfy).symm
  have hcard : #(ℕ → Bool) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
    simp
  exact hcard ▸ Cardinal.mk_le_of_injective hι

private noncomputable def stabilizerPuncturedMulEquiv {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (x : K) :
    _root_.MulAction.stabilizer (K ≃ₜ K) x ≃* ({y : K // y ≠ x} ≃ₜ {y : K // y ≠ x}) := by
  let e : OnePoint {y : K // y ≠ x} ≃ₜ K :=
    OnePoint.equivOfIsEmbeddingOfRangeEq x Subtype.val Topology.IsEmbedding.subtypeVal
      (by ext z; simp)
  have he_symm_infty : e.symm x = ∞ :=
    e.symm_apply_eq.mpr (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _).symm
  have he_symm_coe : ∀ y : {y : K // y ≠ x}, e.symm y.1 = (y : OnePoint {y : K // y ≠ x}) :=
    fun y ↦ e.symm_apply_eq.mpr (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ y).symm
  let res : _root_.MulAction.stabilizer (K ≃ₜ K) x →
      ({y : K // y ≠ x} ≃ₜ {y : K // y ≠ x}) := fun g ↦
    have hg : g.1 x = x := _root_.MulAction.mem_stabilizer_iff.mp g.2
    have hgs : g.1.symm x = x := g.1.symm_apply_eq.mpr hg.symm
    { toFun := fun y ↦ ⟨g.1 y.1, fun h ↦ y.2 (g.1.injective (h.trans hg.symm))⟩
      invFun := fun y ↦ ⟨g.1.symm y.1, fun h ↦ y.2 (g.1.symm.injective (h.trans hgs.symm))⟩
      left_inv := fun y ↦ Subtype.ext (g.1.symm_apply_apply y.1)
      right_inv := fun y ↦ Subtype.ext (g.1.apply_symm_apply y.1)
      continuous_toFun := (g.1.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.1.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let extH : ({y : K // y ≠ x} ≃ₜ {y : K // y ≠ x}) →
      _root_.MulAction.stabilizer (K ≃ₜ K) x := fun h ↦
    ⟨e.symm.trans (h.onePointCongr.trans e), _root_.MulAction.mem_stabilizer_iff.mpr <| by
      change e (h.onePointCongr (e.symm x)) = x
      rw [he_symm_infty]
      exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty _ _ _ _⟩
  refine
    { toFun := res
      invFun := extH
      left_inv := fun g ↦ Subtype.ext <| _root_.Homeomorph.ext fun z ↦ by
        by_cases hzx : z = x
        · subst hzx
          exact (_root_.MulAction.mem_stabilizer_iff.mp (extH (res g)).2).trans
            (_root_.MulAction.mem_stabilizer_iff.mp g.2).symm
        · let y : {y : K // y ≠ x} := ⟨z, hzx⟩
          change e ((res g).onePointCongr (e.symm y.1)) = g.1 y.1
          rw [he_symm_coe y]
          exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ (res g y)
      right_inv := fun h ↦ _root_.Homeomorph.ext fun y ↦ Subtype.ext <| by
        change e (h.onePointCongr (e.symm y.1)) = (h y).1
        rw [he_symm_coe y]
        exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe _ _ _ _ (h y)
      map_mul' := fun _ _ ↦ _root_.Homeomorph.ext fun _ ↦ Subtype.ext rfl }

/-- Group isomorphism between the point stabilizer of `x : ℕ → Bool` in `(ℕ → Bool) ≃ₜ (ℕ → Bool)`
and the homeomorphism group `(ℕ × (ℕ → Bool)) ≃ₜ (ℕ × (ℕ → Bool))`, obtained by restricting
stabilizer elements to the punctured Cantor space `{y : ℕ → Bool // y ≠ x}` (whose homeomorphisms
extend uniquely to `ℕ → Bool` by compactness and Hausdorffness) and transporting along
`PiNat.puncturedCantorHomeomorph x`. -/
noncomputable def cantorPointStabilizerMulEquiv (x : ℕ → Bool) :
    _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x ≃*
      ((ℕ × (ℕ → Bool)) ≃ₜ (ℕ × (ℕ → Bool))) :=
  (stabilizerPuncturedMulEquiv x).trans
    (_root_.Homeomorph.homeoCongr (PiNat.puncturedCantorHomeomorph x))

/-- Pointwise evaluation of `Homeomorph.cantorPointStabilizerMulEquiv` along
`PiNat.puncturedCantorHomeomorph x`. -/
@[simp, grind =]
theorem cantorPointStabilizerMulEquiv_apply_puncturedCantorHomeomorph (x : ℕ → Bool)
    (g : _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x)
    (y : {y : ℕ → Bool // y ≠ x}) :
    cantorPointStabilizerMulEquiv x g (PiNat.puncturedCantorHomeomorph x y) =
      PiNat.puncturedCantorHomeomorph x
        ⟨g.1 y.1, fun h ↦
          y.2 (g.1.injective (h.trans (_root_.MulAction.mem_stabilizer_iff.mp g.2).symm))⟩ := by
  simp [cantorPointStabilizerMulEquiv, stabilizerPuncturedMulEquiv]

/-- Every point stabilizer `MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x` in Cantor space has
precisely `2 ^ Cardinal.continuum` maximal subgroups. -/
theorem card_maximalSubgroups_cantorPointStabilizer (x : ℕ → Bool) :
    #{M : Subgroup (_root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x) | IsCoatom M} =
      2 ^ Cardinal.continuum :=
  (card_maximalSubgroups_congr (cantorPointStabilizerMulEquiv x)).trans
    card_maximalSubgroups_nat_prod_cantor

/-- There exists a family `S` of `2 ^ Cardinal.continuum` subgroups of `(ℕ → Bool) ≃ₜ (ℕ → Bool)`
such that every subgroup `H ∈ S` generates `(ℕ → Bool) ≃ₜ (ℕ → Bool)` upon adjoining two elements
`g₁, g₂`. -/
theorem exists_two_pow_continuum_two_step_generators_cantor :
    ∃ S : _root_.Set (Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool))),
      #S = 2 ^ Cardinal.continuum ∧
        ∀ H ∈ S, ∃ g₁ g₂ : (ℕ → Bool) ≃ₜ (ℕ → Bool),
          Subgroup.closure ((H : _root_.Set ((ℕ → Bool) ≃ₜ (ℕ → Bool))) ∪ {g₁, g₂}) = ⊤ := by
  let x₀ : ℕ → Bool := fun _ ↦ false
  let G₀ : Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) :=
    _root_.MulAction.stabilizer ((ℕ → Bool) ≃ₜ (ℕ → Bool)) x₀
  obtain ⟨g₂, hG₀_sup⟩ :=
    exists_sup_closure_singleton_eq_top_of_isCoatom (isCoatom_stabilizer_cantor x₀)
  let φ : Subgroup G₀ → Subgroup ((ℕ → Bool) ≃ₜ (ℕ → Bool)) := fun M ↦ M.map G₀.subtype
  have hφ_inj : Injective φ := Subgroup.map_injective G₀.subtype_injective
  refine ⟨φ '' {M : Subgroup G₀ | IsCoatom M}, ?_, ?_⟩
  · rw [Cardinal.mk_image_eq hφ_inj]
    exact card_maximalSubgroups_cantorPointStabilizer x₀
  · rintro _ ⟨M, hM, rfl⟩
    obtain ⟨k, hM_sup⟩ := exists_sup_closure_singleton_eq_top_of_isCoatom hM
    let g₁ : (ℕ → Bool) ≃ₜ (ℕ → Bool) := k.1
    have hφM_sup : φ M ⊔ Subgroup.closure {g₁} = G₀ := by
      calc
        φ M ⊔ Subgroup.closure {g₁}
          = M.map G₀.subtype ⊔ (Subgroup.closure {k}).map G₀.subtype := by
              rw [MonoidHom.map_closure, image_singleton]; rfl
        _ = (M ⊔ Subgroup.closure {k}).map G₀.subtype := (Subgroup.map_sup M _ G₀.subtype).symm
        _ = (⊤ : Subgroup G₀).map G₀.subtype := by rw [hM_sup]
        _ = G₀ := by ext h; simp [Subgroup.mem_map]
    refine ⟨g₁, g₂, ?_⟩
    rw [singleton_union.symm, Subgroup.closure_union, Subgroup.closure_union, (φ M).closure_eq,
      ← sup_assoc, hφM_sup, hG₀_sup]

end CantorPointStabilizers

end Homeomorph

end Papers.arxiv_2608_28211
