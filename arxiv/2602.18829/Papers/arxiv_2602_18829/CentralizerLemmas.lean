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

public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Quotient Intersection and Derived Centralizer Lemmas

Complete, `sorry`-free, formalization (under standard Lean axioms) of Section 3 (`02.tex:162–194`)
of Sathasivam
Kalithasan and Viji Z. Thomas, *On the decidability of the integrability of finite groups*
(`arXiv:2602.18829`), together with the commutator-linearity helper lemmas used downstream.

For an arbitrary group $H$, let $K = C_H([H, H])$ be the centralizer of the derived subgroup and
$Z_G = K \cap [H, H]$; when $H$ is an integral of a group $G$ (meaning $e : [H, H] \simeq^* G$),
$Z_G$ identifies with $Z(G)$ and $K$ captures the centralizer of the derived subgroup inside $H$.

## Main declarations

- **Quotient intersection**:
  `Papers.arxiv_2602_18829.quotient_map_inf_eq_bot`,
  `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq`,
  `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq_def`,
  `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq_apply`,
  `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq_injective`,
  `Papers.arxiv_2602_18829.exists_injective_hom_quotient_map_of_inf_eq`.
- **Commutator linearity on $C_H([H, H])$**:
  `Papers.arxiv_2602_18829.commutatorElement_mul_left_of_mem_centralizer`,
  `Papers.arxiv_2602_18829.commutatorElement_pow_left_of_mem_centralizer`.
- **Properties (i)–(xi) of $K = C_H([H, H])$**:
  - (i) `Papers.arxiv_2602_18829.commutator_centralizer_commutator_eq_bot`
  - (ii) `Papers.arxiv_2602_18829.centralizer_commutator_inf_commutator_eq_map_center`,
    `Papers.arxiv_2602_18829.centralizerCommutatorInfCommutatorMulEquivCenter`,
    `Papers.arxiv_2602_18829.nonempty_centralizer_commutator_inf_commutator_mulEquiv_center`
  - (iii) `Papers.arxiv_2602_18829.ker_mk'_comp_centralizer_commutator_subtype`,
    `Papers.arxiv_2602_18829.range_mk'_comp_centralizer_commutator_subtype`,
    `Papers.arxiv_2602_18829.commutatorQuotientCentralizerCommutatorMulEquiv`,
    `Papers.arxiv_2602_18829.commutatorQuotientCentralizerCommutatorMulEquivOfIso`
  - (iv) `Papers.arxiv_2602_18829.normal_centralizer_commutator_inf_commutator`,
    `Papers.arxiv_2602_18829.quotient_centralizer_commutator_inf_quotient_commutator_eq_bot`
  - (v) `Papers.arxiv_2602_18829.quotientCentralizerCommutatorToAbelianizationInjHom`,
    `Papers.arxiv_2602_18829.quotientCentralizerCommutatorToAbelianizationInjHom_injective`,
    `Papers.arxiv_2602_18829.exists_injective_hom_quotient_centralizer_commutator_abelianization`
  - (vi) `Papers.arxiv_2602_18829.characteristic_centralizer_commutator_inf_commutator`,
    `Papers.arxiv_2602_18829.centralizer_commutator_inf_commutator_subgroupOf_le_center`
  - (vii) `Papers.arxiv_2602_18829.normal_centralizer_commutator`,
    `Papers.arxiv_2602_18829.characteristic_centralizer_commutator`,
    `Papers.arxiv_2602_18829.map_centralizer_commutator_le_center_quotient`
  - (viii) `Papers.arxiv_2602_18829.commutator_centralizer_commutator_top_le`,
    `Papers.arxiv_2602_18829.commutatorElement_mem_centralizer_inf_commutator`
  - (ix) `Papers.arxiv_2602_18829.center_le_centralizer_commutator`,
    `Papers.arxiv_2602_18829.center_subgroupOf_centralizer_le_center`
  - (x) `Papers.arxiv_2602_18829.isNilpotent_centralizer_commutator`,
    `Papers.arxiv_2602_18829.nilpotencyClass_centralizer_commutator_le_two`
  - (xi) `Papers.arxiv_2602_18829.pow_mem_center_of_mem_centralizer_commutator`,
    `Papers.arxiv_2602_18829.pow_exponent_mem_center_of_mem_centralizer_commutator`,
    `Papers.arxiv_2602_18829.pow_exponent_mem_center_of_mem_centralizer_commutator_of_iso`,
    `Papers.arxiv_2602_18829.closure_pow_centralizer_commutator_le_center`,
    `Papers.arxiv_2602_18829.closure_pow_exponent_centralizer_commutator_le_center`,
    `Papers.arxiv_2602_18829.closure_pow_exponent_centralizer_commutator_le_center_of_iso`

## Source correspondence

- `02.tex`:
  - Lemma `\label{intersection of quotient}` (`02.tex:162–164`):
    `Papers.arxiv_2602_18829.quotient_map_inf_eq_bot`,
    `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq`,
    `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq_injective`,
    `Papers.arxiv_2602_18829.exists_injective_hom_quotient_map_of_inf_eq`.
  - Lemma `\label{Basic properties of K}` (`02.tex:166–194`), parts `(i)`–`(xi)`, plus the
    commutator linearity identities used in the proof of `(xi)` (`02.tex:192`).

## Formalization Notes

- In Lemma `\label{Basic properties of K}`(iii) (`02.tex:171`), the source prints $G/Z$; from the
  rest of the lemma and `\cite[Theorem 3.2]{ACC2024}`, $Z$ denotes $Z(G)$ (`Subgroup.center G`),
  and the quotient isomorphism holds for $G \simeq^* [H, H]$ as
  `Papers.arxiv_2602_18829.commutatorQuotientCentralizerCommutatorMulEquivOfIso`.
- In Lemma `\label{Basic properties of K}`(xi) (`02.tex:179`), the exponent $n$ of $G$ is guarded
  against Mathlib's totalized `Monoid.exponent = 0` default by explicit
  `Monoid.ExponentExists ↥(commutator H)` and `Monoid.ExponentExists G` hypotheses (without
  narrowing to finite groups) in
  `Papers.arxiv_2602_18829.pow_exponent_mem_center_of_mem_centralizer_commutator`,
  `Papers.arxiv_2602_18829.pow_exponent_mem_center_of_mem_centralizer_commutator_of_iso`, and
  their subgroup closure corollaries, alongside the unconditional annihilator version
  `Papers.arxiv_2602_18829.pow_mem_center_of_mem_centralizer_commutator`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2602_18829

open Subgroup

/-! ### Quotient intersection lemma -/

section QuotientIntersection

/-- If $A \cap B = C$ with $C \trianglelefteq G$, then the images of $A$ and $B$ in $G / C$ have
trivial intersection. -/
theorem quotient_map_inf_eq_bot {G : Type*} [Group G] {A B C : Subgroup G} [C.Normal]
    (hAB : A ⊓ B = C) :
    A.map (QuotientGroup.mk' C) ⊓ B.map (QuotientGroup.mk' C) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
  have hca : a⁻¹ * b ∈ C := QuotientGroup.eq.mp hba.symm
  have ha' : a⁻¹ * b ∈ A := (hAB ▸ inf_le_left) hca
  have hbA : b ∈ A := by simpa only [mul_inv_cancel_left] using A.mul_mem ha ha'
  have hbC : b ∈ C := hAB ▸ mem_inf.mpr ⟨hbA, hb⟩
  exact mem_bot.mpr (hba.symm.trans ((QuotientGroup.eq_one_iff b).mpr hbC))

/-- Given subgroups $A, B \le G$ and normal subgroups $C, A \trianglelefteq G$ with
$A \cap B = C$, the canonical homomorphism from $B / C$ (realized as `B.map (QuotientGroup.mk' C)`)
into $G / A$. -/
def quotientMapInjHomOfInfEq {G : Type*} [Group G] {A B C : Subgroup G} [C.Normal] [A.Normal]
    (hAB : A ⊓ B = C) :
    ↥(B.map (QuotientGroup.mk' C)) →* G ⧸ A :=
  (QuotientGroup.map C A (MonoidHom.id G) fun _ hc ↦ (hAB ▸ inf_le_left) hc).comp
    (B.map (QuotientGroup.mk' C)).subtype

/-- Definitional unfolding of `Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq`. -/
theorem quotientMapInjHomOfInfEq_def {G : Type*} [Group G] {A B C : Subgroup G}
    [C.Normal] [A.Normal] (hAB : A ⊓ B = C) :
    quotientMapInjHomOfInfEq hAB =
      (QuotientGroup.map C A (MonoidHom.id G) fun _ hc ↦ (hAB ▸ inf_le_left) hc).comp
        (B.map (QuotientGroup.mk' C)).subtype := by
  rfl

@[simp, grind =]
theorem quotientMapInjHomOfInfEq_apply {G : Type*} [Group G] {A B C : Subgroup G}
    [C.Normal] [A.Normal] (hAB : A ⊓ B = C) {b : G}
    (hb : (b : G ⧸ C) ∈ B.map (QuotientGroup.mk' C)) :
    quotientMapInjHomOfInfEq hAB ⟨(b : G ⧸ C), hb⟩ = (b : G ⧸ A) := by
  rfl

/-- Under $A \cap B = C$ with $C, A \trianglelefteq G$, the canonical homomorphism
`Papers.arxiv_2602_18829.quotientMapInjHomOfInfEq` from `B.map (QuotientGroup.mk' C)` to `G ⧸ A`
is injective. -/
theorem quotientMapInjHomOfInfEq_injective {G : Type*} [Group G] {A B C : Subgroup G}
    [C.Normal] [A.Normal] (hAB : A ⊓ B = C) :
    Function.Injective (quotientMapInjHomOfInfEq hAB) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro ⟨x, b, hb, rfl⟩ hx
  simp only [MonoidHom.mem_ker, QuotientGroup.mk'_apply, quotientMapInjHomOfInfEq_apply,
    QuotientGroup.eq_one_iff] at hx
  have hbC : b ∈ C := hAB ▸ mem_inf.mpr ⟨hx, hb⟩
  exact mem_bot.mpr (Subtype.ext ((QuotientGroup.eq_one_iff b).mpr hbC))

/-- Under $A \cap B = C$ with $C, A \trianglelefteq G$, there exists an injective homomorphism from
`B.map (QuotientGroup.mk' C)` into `G ⧸ A`. -/
theorem exists_injective_hom_quotient_map_of_inf_eq {G : Type*} [Group G] {A B C : Subgroup G}
    [C.Normal] [A.Normal] (hAB : A ⊓ B = C) :
    ∃ i : ↥(B.map (QuotientGroup.mk' C)) →* G ⧸ A, Function.Injective i :=
  ⟨quotientMapInjHomOfInfEq hAB, quotientMapInjHomOfInfEq_injective hAB⟩

end QuotientIntersection

/-! ### Commutator linearity on the centralizer of the derived subgroup -/

section CommutatorLinearity

/-- For $k_1, k_2 \in C_H([H, H])$ and $h \in H$, the commutator $[k_1 k_2, h]$ factors as
$[k_1, h] [k_2, h]$. -/
theorem commutatorElement_mul_left_of_mem_centralizer {H : Type*} [Group H] {k₁ k₂ h : H}
    (hk₁ : k₁ ∈ centralizer (_root_.commutator H : Set H))
    (hk₂ : k₂ ∈ centralizer (_root_.commutator H : Set H)) :
    ⁅k₁ * k₂, h⁆ = ⁅k₁, h⁆ * ⁅k₂, h⁆ := by
  have hcomm₁ : k₁ * ⁅k₂, h⁆ = ⁅k₂, h⁆ * k₁ :=
    (hk₁ _ (commutator_mem_commutator (mem_top k₂) (mem_top h))).symm
  have hk₂_comm : ⁅k₂, h⁆ ∈ centralizer (_root_.commutator H : Set H) := by
    have hconj : h * k₂⁻¹ * h⁻¹ ∈ centralizer (_root_.commutator H : Set H) :=
      (normal_centralizer (H := _root_.commutator H)).conj_mem _ (inv_mem hk₂) h
    simpa [commutatorElement_def, mul_assoc] using
      (centralizer (_root_.commutator H : Set H)).mul_mem hk₂ hconj
  have hcomm₂ : ⁅k₂, h⁆ * ⁅k₁, h⁆ = ⁅k₁, h⁆ * ⁅k₂, h⁆ :=
    (hk₂_comm _ (commutator_mem_commutator (mem_top k₁) (mem_top h))).symm
  rw [commutatorElement_mul_left_eq_conj_mul, hcomm₁, mul_inv_cancel_right, hcomm₂]

/-- For $k \in C_H([H, H])$, $n \in \mathbb{N}$, and $h \in H$, $[k^n, h] = [k, h]^n$. -/
theorem commutatorElement_pow_left_of_mem_centralizer {H : Type*} [Group H] {k h : H}
    (hk : k ∈ centralizer (_root_.commutator H : Set H)) (n : ℕ) :
    ⁅k ^ n, h⁆ = ⁅k, h⁆ ^ n := by
  have hcomm : Commute k ⁅k, h⁆ :=
    (hk _ (commutator_mem_commutator (mem_top k) (mem_top h))).symm
  exact (hcomm.commutatorElement_pow_left n).symm

end CommutatorLinearity

/-! ### Basic properties of $K = C_H([H, H])$ -/

section BasicPropertiesOfK

/-- **(i)** The commutator subgroup of $K = C_H([H, H])$ with $[H, H]$ is trivial:
$[K, [H, H]] = \bot$. -/
theorem commutator_centralizer_commutator_eq_bot {H : Type*} [Group H] :
    ⁅centralizer (_root_.commutator H : Set H), _root_.commutator H⁆ = ⊥ :=
  commutator_eq_bot_iff_le_centralizer.mpr le_rfl

/-- **(ii)** Inside any group $H$, $C_H([H, H]) \cap [H, H]$ equals the image of $Z([H, H])$ in
$H$. -/
theorem centralizer_commutator_inf_commutator_eq_map_center {H : Type*} [Group H] :
    centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H =
      (center ↥(_root_.commutator H)).map (_root_.commutator H).subtype := by
  ext x
  simp only [mem_inf, mem_centralizer_iff, SetLike.mem_coe, mem_map, mem_center_iff,
    coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, Subtype.forall,
    Subtype.ext_iff]
  exact ⟨fun ⟨hK, hx⟩ ↦ ⟨hx, fun g hg ↦ hK g hg⟩, fun ⟨hx, hZ⟩ ↦ ⟨fun g hg ↦ hZ g hg, hx⟩⟩

/-- **(ii, isomorphism form)** Given an isomorphism $e : [H, H] \simeq^* G$, the explicit group
isomorphism $C_H([H, H]) \cap [H, H] \simeq^* Z(G)$. -/
noncomputable def centralizerCommutatorInfCommutatorMulEquivCenter {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G) :
    ↥(centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H) ≃* ↥(center G) :=
  ((MulEquiv.subgroupCongr (centralizer_commutator_inf_commutator_eq_map_center (H := H))).trans
    ((center ↥(_root_.commutator H)).equivMapOfInjective (_root_.commutator H).subtype
      (_root_.commutator H).subtype_injective).symm).trans
    (centerCongr e)

/-- Definitional unfolding of
`Papers.arxiv_2602_18829.centralizerCommutatorInfCommutatorMulEquivCenter`. -/
theorem centralizerCommutatorInfCommutatorMulEquivCenter_def {H G : Type*} [Group H] [Group G]
    (e : _root_.commutator H ≃* G) :
    centralizerCommutatorInfCommutatorMulEquivCenter e =
      ((MulEquiv.subgroupCongr (centralizer_commutator_inf_commutator_eq_map_center (H := H))).trans
        ((center ↥(_root_.commutator H)).equivMapOfInjective (_root_.commutator H).subtype
          (_root_.commutator H).subtype_injective).symm).trans
        (centerCongr e) := by
  rfl

@[simp, grind =]
theorem coe_centralizerCommutatorInfCommutatorMulEquivCenter_apply {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G)
    (x : ↥(centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) :
    (centralizerCommutatorInfCommutatorMulEquivCenter e x : G) = e ⟨x.1, x.2.2⟩ := by
  let emb := (center ↥(_root_.commutator H)).equivMapOfInjective
    (_root_.commutator H).subtype (_root_.commutator H).subtype_injective
  let y := (MulEquiv.subgroupCongr (centralizer_commutator_inf_commutator_eq_map_center (H := H))) x
  have hval : (emb (emb.symm y) : H) = (y : H) := congrArg Subtype.val (emb.apply_symm_apply y)
  have hy : (emb.symm y).1 = ⟨x.1, x.2.2⟩ := Subtype.ext hval
  change (e (emb.symm y).1 : G) = e ⟨x.1, x.2.2⟩
  rw [hy]

@[simp, grind =]
theorem coe_centralizerCommutatorInfCommutatorMulEquivCenter_symm_apply {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G) (z : ↥(center G)) :
    ((centralizerCommutatorInfCommutatorMulEquivCenter e).symm z : H) = (e.symm z.1 : H) := by
  rfl

/-- **(ii, existence form)** If $e : [H, H] \simeq^* G$, then
$C_H([H, H]) \cap [H, H] \simeq^* Z(G)$ is nonempty. -/
theorem nonempty_centralizer_commutator_inf_commutator_mulEquiv_center {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G) :
    Nonempty
      (↥(centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H) ≃* ↥(center G)) :=
  ⟨centralizerCommutatorInfCommutatorMulEquivCenter e⟩

/-- The kernel of the quotient map $H \to H / C_H([H, H])$ restricted to $[H, H]$ is
$Z([H, H])$. -/
theorem ker_mk'_comp_centralizer_commutator_subtype {H : Type*} [Group H] :
    ((QuotientGroup.mk' (centralizer (_root_.commutator H : Set H))).comp
      (_root_.commutator H).subtype).ker = center ↥(_root_.commutator H) := by
  ext ⟨x, hx⟩
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, mem_centralizer_iff, SetLike.mem_coe, mem_center_iff,
    Subtype.forall, Subtype.ext_iff]
  rfl

/-- The range of the quotient map $H \to H / C_H([H, H])$ restricted to $[H, H]$ is
$[H / C_H([H, H]), H / C_H([H, H])]$. -/
theorem range_mk'_comp_centralizer_commutator_subtype {H : Type*} [Group H] :
    ((QuotientGroup.mk' (centralizer (_root_.commutator H : Set H))).comp
      (_root_.commutator H).subtype).range =
      _root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H)) := by
  rw [← map_commutator_of_surjective
    (QuotientGroup.mk'_surjective (centralizer (_root_.commutator H : Set H)))]
  ext q
  simp [MonoidHom.mem_range, mem_map]

/-- **(iii)** For every group $H$ and $K = C_H([H, H])$, the derived subgroup $[H/K, H/K]$ is
isomorphic to $[H, H] / Z([H, H])$. -/
noncomputable def commutatorQuotientCentralizerCommutatorMulEquiv {H : Type*} [Group H] :
    ↥(_root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H))) ≃*
      ↥(_root_.commutator H) ⧸ center ↥(_root_.commutator H) :=
  ((MulEquiv.subgroupCongr (range_mk'_comp_centralizer_commutator_subtype (H := H))).symm.trans
    (QuotientGroup.quotientKerEquivRange
      ((QuotientGroup.mk' (centralizer (_root_.commutator H : Set H))).comp
        (_root_.commutator H).subtype)).symm).trans
    (QuotientGroup.quotientMulEquivOfEq (ker_mk'_comp_centralizer_commutator_subtype (H := H)))

/-- Definitional unfolding of
`Papers.arxiv_2602_18829.commutatorQuotientCentralizerCommutatorMulEquiv`. -/
theorem commutatorQuotientCentralizerCommutatorMulEquiv_def {H : Type*} [Group H] :
    (commutatorQuotientCentralizerCommutatorMulEquiv (H := H)) =
      ((MulEquiv.subgroupCongr (range_mk'_comp_centralizer_commutator_subtype (H := H))).symm.trans
        (QuotientGroup.quotientKerEquivRange
          ((QuotientGroup.mk' (centralizer (_root_.commutator H : Set H))).comp
            (_root_.commutator H).subtype)).symm).trans
        (QuotientGroup.quotientMulEquivOfEq
          (ker_mk'_comp_centralizer_commutator_subtype (H := H))) := by
  rfl

@[simp]
theorem coe_commutatorQuotientCentralizerCommutatorMulEquiv_symm_mk {H : Type*} [Group H]
    (x : ↥(_root_.commutator H)) :
    ((commutatorQuotientCentralizerCommutatorMulEquiv.symm
      (x : ↥(_root_.commutator H) ⧸ center ↥(_root_.commutator H)) :
      ↥(_root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H)))) :
      H ⧸ centralizer (_root_.commutator H : Set H)) =
      ((x : H) : H ⧸ centralizer (_root_.commutator H : Set H)) := by
  let φ := (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H))).comp
    (_root_.commutator H).subtype
  have hmk : (QuotientGroup.quotientMulEquivOfEq
      (ker_mk'_comp_centralizer_commutator_subtype (H := H))).symm
      (x : ↥(_root_.commutator H) ⧸ center ↥(_root_.commutator H)) = (x : _ ⧸ φ.ker) := rfl
  change ((QuotientGroup.quotientKerEquivRange φ ((QuotientGroup.quotientMulEquivOfEq
    (ker_mk'_comp_centralizer_commutator_subtype (H := H))).symm
    (x : ↥(_root_.commutator H) ⧸ center ↥(_root_.commutator H))) : φ.range) :
    H ⧸ centralizer (_root_.commutator H : Set H)) =
    ((x : H) : H ⧸ centralizer (_root_.commutator H : Set H))
  rw [hmk, TauCeti.QuotientGroup.quotientKerEquivRange_apply_mk]
  rfl

@[simp]
theorem commutatorQuotientCentralizerCommutatorMulEquiv_apply_mk {H : Type*} [Group H]
    (x : ↥(_root_.commutator H))
    (hx : ((x : H) : H ⧸ centralizer (_root_.commutator H : Set H)) ∈
      _root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H))) :
    commutatorQuotientCentralizerCommutatorMulEquiv
      ⟨((x : H) : H ⧸ centralizer (_root_.commutator H : Set H)), hx⟩ =
      (x : ↥(_root_.commutator H) ⧸ center ↥(_root_.commutator H)) := by
  symm
  rw [← MulEquiv.symm_apply_eq]
  ext1
  exact coe_commutatorQuotientCentralizerCommutatorMulEquiv_symm_mk x

/-- **(iii, transported along $e : [H, H] \simeq^* G$)** For any isomorphism
$e : [H, H] \simeq^* G$ and $K = C_H([H, H])$, $[H/K, H/K] \simeq^* G / Z(G)$. -/
noncomputable def commutatorQuotientCentralizerCommutatorMulEquivOfIso {H G : Type*}
    [Group H] [Group G] (e : _root_.commutator H ≃* G) :
    ↥(_root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H))) ≃* G ⧸ center G :=
  commutatorQuotientCentralizerCommutatorMulEquiv.trans
    (QuotientGroup.congr (center ↥(_root_.commutator H)) (center G) e (map_center_eq e))

/-- Definitional unfolding of
`Papers.arxiv_2602_18829.commutatorQuotientCentralizerCommutatorMulEquivOfIso`. -/
theorem commutatorQuotientCentralizerCommutatorMulEquivOfIso_def {H G : Type*} [Group H] [Group G]
    (e : _root_.commutator H ≃* G) :
    commutatorQuotientCentralizerCommutatorMulEquivOfIso e =
      commutatorQuotientCentralizerCommutatorMulEquiv.trans
        (QuotientGroup.congr (center ↥(_root_.commutator H)) (center G) e (map_center_eq e)) := by
  rfl

@[simp]
theorem coe_commutatorQuotientCentralizerCommutatorMulEquivOfIso_symm_mk {H G : Type*}
    [Group H] [Group G] (e : _root_.commutator H ≃* G) (g : G) :
    (((commutatorQuotientCentralizerCommutatorMulEquivOfIso e).symm (g : G ⧸ center G) :
      ↥(_root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H)))) :
      H ⧸ centralizer (_root_.commutator H : Set H)) =
      (((e.symm g : ↥(_root_.commutator H)) : H) :
        H ⧸ centralizer (_root_.commutator H : Set H)) := by
  simp [commutatorQuotientCentralizerCommutatorMulEquivOfIso]

@[simp]
theorem commutatorQuotientCentralizerCommutatorMulEquivOfIso_apply_mk {H G : Type*}
    [Group H] [Group G] (e : _root_.commutator H ≃* G) (x : ↥(_root_.commutator H))
    (hx : ((x : H) : H ⧸ centralizer (_root_.commutator H : Set H)) ∈
      _root_.commutator (H ⧸ centralizer (_root_.commutator H : Set H))) :
    commutatorQuotientCentralizerCommutatorMulEquivOfIso e
      ⟨((x : H) : H ⧸ centralizer (_root_.commutator H : Set H)), hx⟩ = (e x : G ⧸ center G) := by
  simp [commutatorQuotientCentralizerCommutatorMulEquivOfIso]

/-- The subgroup $Z_G = C_H([H, H]) \cap [H, H]$ is normal in $H$. -/
theorem normal_centralizer_commutator_inf_commutator {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H).Normal :=
  inferInstance

/-- **(iv)** Let $Z_G = C_H([H, H]) \cap [H, H]$. Then the images of $C_H([H, H])$ and
$[H, H]$ in $H / Z_G$ intersect trivially. -/
theorem quotient_centralizer_commutator_inf_quotient_commutator_eq_bot {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H)).map
        (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) ⊓
      (_root_.commutator H).map
        (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) =
      ⊥ :=
  quotient_map_inf_eq_bot rfl

/-- **(v)** The canonical homomorphism from $K / Z_G$ (realized as the image of
$K = C_H([H, H])$ in $H / (K \cap [H, H])$) into the abelianization $H / [H, H]$. -/
def quotientCentralizerCommutatorToAbelianizationInjHom {H : Type*} [Group H] :
    ↥((centralizer (_root_.commutator H : Set H)).map
      (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H))) →*
      H ⧸ _root_.commutator H :=
  quotientMapInjHomOfInfEq (inf_comm (_root_.commutator H) _)

/-- Definitional unfolding of
`Papers.arxiv_2602_18829.quotientCentralizerCommutatorToAbelianizationInjHom`. -/
theorem quotientCentralizerCommutatorToAbelianizationInjHom_def {H : Type*} [Group H] :
    (quotientCentralizerCommutatorToAbelianizationInjHom (H := H)) =
      quotientMapInjHomOfInfEq (inf_comm (_root_.commutator H) _) := by
  rfl

@[simp, grind =]
theorem quotientCentralizerCommutatorToAbelianizationInjHom_apply {H : Type*} [Group H] {k : H}
    (hk : (k : H ⧸ (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) ∈
      (centralizer (_root_.commutator H : Set H)).map
        (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H))) :
    quotientCentralizerCommutatorToAbelianizationInjHom
      ⟨(k : H ⧸ (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)), hk⟩ =
      (k : H ⧸ _root_.commutator H) := by
  rfl

/-- **(v)** The canonical homomorphism
`Papers.arxiv_2602_18829.quotientCentralizerCommutatorToAbelianizationInjHom` from $K / Z_G$ into
$H / [H, H]$ is injective. -/
theorem quotientCentralizerCommutatorToAbelianizationInjHom_injective {H : Type*} [Group H] :
    Function.Injective (quotientCentralizerCommutatorToAbelianizationInjHom (H := H)) :=
  quotientMapInjHomOfInfEq_injective (inf_comm (_root_.commutator H) _)

/-- **(v, existence form)** There exists an injective homomorphism from $K / Z_G$ into
$H / [H, H]$. -/
theorem exists_injective_hom_quotient_centralizer_commutator_abelianization {H : Type*} [Group H] :
    ∃ i : ↥((centralizer (_root_.commutator H : Set H)).map
        (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H))) →*
        H ⧸ _root_.commutator H,
      Function.Injective i :=
  ⟨quotientCentralizerCommutatorToAbelianizationInjHom,
    quotientCentralizerCommutatorToAbelianizationInjHom_injective⟩

/-- **(vi, part 1)** The subgroup $Z_G = C_H([H, H]) \cap [H, H]$ is characteristic in $H$. -/
theorem characteristic_centralizer_commutator_inf_commutator {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H).Characteristic := by
  rw [centralizer_commutator_inf_commutator_eq_map_center]
  exact characteristic_of_characteristic_of_characteristic

/-- **(vi, part 2)** The subgroup $Z_G = C_H([H, H]) \cap [H, H]$ lies in the center of
$K = C_H([H, H])$. -/
theorem centralizer_commutator_inf_commutator_subgroupOf_le_center {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H).subgroupOf
        (centralizer (_root_.commutator H : Set H)) ≤
      center ↥(centralizer (_root_.commutator H : Set H)) := by
  intro x hx
  rw [mem_center_iff]
  intro k
  ext1
  exact (k.2 x.1 hx.2).symm

/-- **(vii, part 1a)** The centralizer $K = C_H([H, H])$ is characteristic in $H$. -/
theorem characteristic_centralizer_commutator {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H)).Characteristic :=
  inferInstance

/-- **(vii, part 1b)** The centralizer $K = C_H([H, H])$ is normal in $H$. -/
theorem normal_centralizer_commutator {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H)).Normal :=
  inferInstance

/-- **(viii, subgroup form)** For $K = C_H([H, H])$, $[K, H] \le K \cap [H, H]$. -/
theorem commutator_centralizer_commutator_top_le {H : Type*} [Group H] :
    ⁅centralizer (_root_.commutator H : Set H), (⊤ : Subgroup H)⁆ ≤
      centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H :=
  le_inf (commutator_le_left _ _) (commutator_mono le_top le_rfl)

/-- **(viii, element form)** For $k \in C_H([H, H])$ and $h \in H$, the commutator $[k, h]$ lies
in $C_H([H, H]) \cap [H, H]$. -/
theorem commutatorElement_mem_centralizer_inf_commutator {H : Type*} [Group H] {k : H}
    (hk : k ∈ centralizer (_root_.commutator H : Set H)) (h : H) :
    ⁅k, h⁆ ∈ centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H :=
  commutator_centralizer_commutator_top_le (commutator_mem_commutator hk (mem_top h))

/-- **(vii, part 2)** The image of $K = C_H([H, H])$ in $H / Z_G$ (where
$Z_G = C_H([H, H]) \cap [H, H]$) lies in the center of $H / Z_G$. -/
theorem map_centralizer_commutator_le_center_quotient {H : Type*} [Group H] :
    (centralizer (_root_.commutator H : Set H)).map
        (QuotientGroup.mk' (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) ≤
      center (H ⧸ (centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H)) := by
  rintro _ ⟨k, hk, rfl⟩
  rw [mem_center_iff]
  intro q
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      QuotientGroup.eq_one_iff]
    have hcomm : ⁅h, k⁆ ∈ centralizer (_root_.commutator H : Set H) ⊓ _root_.commutator H := by
      rw [← commutatorElement_inv]
      exact inv_mem (commutatorElement_mem_centralizer_inf_commutator hk h)
    simpa [commutatorElement_def, mul_assoc] using hcomm

/-- **(ix, inclusion)** The center $Z(H)$ is contained in $K = C_H([H, H])$. -/
theorem center_le_centralizer_commutator {H : Type*} [Group H] :
    center H ≤ centralizer (_root_.commutator H : Set H) :=
  center_le_centralizer _

/-- **(ix, center inclusion)** The center $Z(H)$ (as a subgroup of $K = C_H([H, H])$) is
contained in $Z(K)$. -/
theorem center_subgroupOf_centralizer_le_center {H : Type*} [Group H] :
    (center H).subgroupOf (centralizer (_root_.commutator H : Set H)) ≤
      center ↥(centralizer (_root_.commutator H : Set H)) := by
  intro x hx
  rw [mem_center_iff]
  intro k
  ext1
  exact mem_center_iff.mp hx k.1

end BasicPropertiesOfK

/-- **(x, nilpotency)** For any group $H$, $K = C_H([H, H])$ is nilpotent. -/
theorem isNilpotent_centralizer_commutator {H : Type*} [Group H] :
    Group.IsNilpotent ↥(Subgroup.centralizer (_root_.commutator H : Set H)) :=
  Subgroup.isNilpotent_centralizer_commutator H

/-- **(x, nilpotency class)** For any group $H$, $K = C_H([H, H])$ has nilpotency class at most
$2$. -/
theorem nilpotencyClass_centralizer_commutator_le_two {H : Type*} [Group H] :
    Group.nilpotencyClass ↥(Subgroup.centralizer (_root_.commutator H : Set H)) ≤ 2 :=
  Subgroup.nilpotencyClass_centralizer_commutator_le H

section PowerInCenter

/-- **(xi, annihilator form)** If every element $g \in [H, H]$ satisfies $g^n = 1$, then for
every $k \in C_H([H, H])$, $k^n \in Z(H)$. -/
theorem pow_mem_center_of_mem_centralizer_commutator {H : Type*} [Group H] {n : ℕ}
    (hn : ∀ g ∈ _root_.commutator H, g ^ n = 1) {k : H}
    (hk : k ∈ centralizer (_root_.commutator H : Set H)) :
    k ^ n ∈ center H := by
  rw [mem_center_iff]
  intro h
  rw [eq_comm, ← commutatorElement_eq_one_iff_mul_comm,
    commutatorElement_pow_left_of_mem_centralizer hk n]
  exact hn ⁅k, h⁆ (commutator_mem_commutator (mem_top k) (mem_top h))

/-- **(xi, exponent form)** When $[H, H]$ has finite exponent, $k^{\exp([H, H])} \in Z(H)$ for
every $k \in C_H([H, H])$. -/
theorem pow_exponent_mem_center_of_mem_centralizer_commutator {H : Type*} [Group H]
    (hexp : Monoid.ExponentExists ↥(_root_.commutator H)) {k : H}
    (hk : k ∈ centralizer (_root_.commutator H : Set H)) :
    k ^ Monoid.exponent ↥(_root_.commutator H) ∈ center H := by
  classical
  refine pow_mem_center_of_mem_centralizer_commutator (fun g hg ↦ ?_) hk
  have hpow :
      (⟨g, hg⟩ : ↥(_root_.commutator H)) ^ Monoid.exponent ↥(_root_.commutator H) = 1 := by
    rw [Monoid.exponent, dite_eq_left hexp]
    exact (Nat.find_spec hexp).2 ⟨g, hg⟩
  simpa only [SubmonoidClass.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow

/-- **(xi, transported exponent form)** When $e : [H, H] \simeq^* G$ and $G$ has finite exponent,
$k^{\exp(G)} \in Z(H)$ for every $k \in C_H([H, H])$. -/
theorem pow_exponent_mem_center_of_mem_centralizer_commutator_of_iso {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G) (hexp : Monoid.ExponentExists G) {k : H}
    (hk : k ∈ centralizer (_root_.commutator H : Set H)) :
    k ^ Monoid.exponent G ∈ center H := by
  obtain ⟨n, hn, hpow⟩ := hexp
  have hexpH : Monoid.ExponentExists ↥(_root_.commutator H) :=
    ⟨n, hn, fun x ↦ e.injective (by simpa only [map_pow, map_one] using hpow (e x))⟩
  rw [← Monoid.exponent_eq_of_mulEquiv e]
  exact pow_exponent_mem_center_of_mem_centralizer_commutator hexpH hk

/-- **(xi, subgroup closure form)** If every element $g \in [H, H]$ satisfies $g^n = 1$, then
the subgroup $\langle k^n \mid k \in C_H([H, H]) \rangle$ is contained in $Z(H)$. -/
theorem closure_pow_centralizer_commutator_le_center {H : Type*} [Group H] {n : ℕ}
    (hn : ∀ g ∈ _root_.commutator H, g ^ n = 1) :
    closure { x : H | ∃ k ∈ centralizer (_root_.commutator H : Set H), k ^ n = x } ≤
      center H := by
  rw [closure_le]
  rintro _ ⟨k, hk, rfl⟩
  exact pow_mem_center_of_mem_centralizer_commutator hn hk

/-- **(xi, subgroup closure exponent form)** When $[H, H]$ has finite exponent, the subgroup
$K^{\exp([H, H])} = \langle k^{\exp([H, H])} \mid k \in C_H([H, H]) \rangle$ is contained in
$Z(H)$. -/
theorem closure_pow_exponent_centralizer_commutator_le_center {H : Type*} [Group H]
    (hexp : Monoid.ExponentExists ↥(_root_.commutator H)) :
    closure
        { x : H | ∃ k ∈ centralizer (_root_.commutator H : Set H),
          k ^ Monoid.exponent ↥(_root_.commutator H) = x } ≤
      center H := by
  rw [closure_le]
  rintro _ ⟨k, hk, rfl⟩
  exact pow_exponent_mem_center_of_mem_centralizer_commutator hexp hk

/-- **(xi, transported subgroup closure exponent form)** When $e : [H, H] \simeq^* G$ and $G$
has finite exponent, the subgroup $K^{\exp(G)} = \langle k^{\exp(G)} \mid k \in C_H([H, H]) \rangle$
is contained in $Z(H)$. -/
theorem closure_pow_exponent_centralizer_commutator_le_center_of_iso {H G : Type*} [Group H]
    [Group G] (e : _root_.commutator H ≃* G) (hexp : Monoid.ExponentExists G) :
    closure
        { x : H | ∃ k ∈ centralizer (_root_.commutator H : Set H), k ^ Monoid.exponent G = x } ≤
      center H := by
  obtain ⟨n, hn, hpow⟩ := hexp
  have hexpH : Monoid.ExponentExists ↥(_root_.commutator H) :=
    ⟨n, hn, fun x ↦ e.injective (by simpa only [map_pow, map_one] using hpow (e x))⟩
  rw [← Monoid.exponent_eq_of_mulEquiv e]
  exact closure_pow_exponent_centralizer_commutator_le_center hexpH

end PowerInCenter

end Papers.arxiv_2602_18829
