module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Aleph

import Papers.arxiv_2608_13086.CT4Spaces
import Papers.arxiv_2608_13086.OrdinalVietoris
import PaperLib.SetTheory.Cardinal.NormalIdeal
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Separation Properties of Ordinal Spaces

Formalizes Section 7b of Yang and Wu ("Axioms of Continuous Separation", `arXiv:2608.13086`):
- Example `countable-ordinal`: every countable ordinal is $CT_3$ (`ct3Space_countable_ordinal`).
- Example `successive-ordinal-T4`: every countable successor ordinal is $CT_4$
  (`ct4Space_countable_succ_ordinal`).
- Lemma `Fodor`: Fodor's pressing-down lemma on uncountable regular ordinals (`fodor_pressing_down`,
  `fodor_pressing_down_aleph_one`), together with the counterexample at $\alpha = \omega_0$
  (`not_fodor_pressing_down_omega0`).
- Example `omega1`: no uncountable ordinal is $CT_2$ (`not_ct2Space_uncountable_ordinal`).

## Main declarations

- `Papers.arxiv_2608_13086.ct3Space_countable_ordinal`: countable ordinals are $CT_3$.
- `Papers.arxiv_2608_13086.ct4Space_countable_succ_ordinal`: countable successor ordinals are
  $CT_4$.
- `Papers.arxiv_2608_13086.not_fodor_pressing_down_omega0`: counterexample showing Lemma `Fodor`
  fails at the countable regular ordinal $\alpha = \omega_0$.
- `Papers.arxiv_2608_13086.fodor_pressing_down`: Fodor's pressing-down lemma for uncountable
  regular ordinals.
- `Papers.arxiv_2608_13086.fodor_pressing_down_aleph_one`: specialization to $\omega_1$.
- `Papers.arxiv_2608_13086.not_ct2Space_uncountable_ordinal`: uncountable ordinals are not
  $CT_2$.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Example `countable-ordinal` (L1421–1443): `ct3Space_countable_ordinal`.
  - Example `successive-ordinal-T4` (L1447–1448): `ct4Space_countable_succ_ordinal`.
  - Lemma `Fodor` (L1453–1457): `not_fodor_pressing_down_omega0`, `fodor_pressing_down`,
    `fodor_pressing_down_aleph_one`.
  - Example `omega1` (L1459–1490): `not_ct2Space_uncountable_ordinal`.

## Formalization notes

- Lemma `Fodor` (`Axioms-of-contiuous-separation_2.tex:1453–1457`, `arXiv:2608.13086`) omits the
  uncountability hypothesis $\alpha > \omega_0$ after defining regularity as
  $\mathrm{cf}(\alpha) = \alpha$; it fails at $\alpha = \omega_0$
  (`not_fodor_pressing_down_omega0`) and holds once `Ordinal.omega0 < α` is added
  (`fodor_pressing_down`).
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Ordinal Set TopologicalSpace Topology
open TopologicalSpace.NonemptyCloseds.VietorisSubspace
  (upperOpen isOpen_upperOpen mem_upperOpen_iff)

private lemma continuousAt_of_open_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (g : U → Y) (hg : Continuous g) (hfg : ∀ p : U, f p.1 = g p) : ContinuousAt f x₀ :=
  (continuousOn_iff_continuous_domRestrict.mpr <|
    (show U.domRestrict f = g from funext hfg) ▸ hg).continuousAt (hU.mem_nhds hx₀)

private lemma exists_Ioc_subset_of_isOpen {α : Ordinal} {U : Set (Set.Iio α)} (hU : IsOpen U)
    {x : Set.Iio α} (hxU : x ∈ U) (hx0 : 0 < x.1) : ∃ z < x, Set.Ioc z x ⊆ U :=
  (nhdsLE_basis_of_exists_lt ⟨⟨0, hx0.trans x.2⟩, hx0⟩).mem_iff.mp
    (nhdsWithin_le_nhds (hU.mem_nhds hxU))

/-! ### Countable Ordinals are $CT_3$ (`countable-ordinal`) -/

section CountableOrdinal

private lemma contPointX {α : Ordinal} {S : Set (pointClosed (Set.Iio α))} :
    Continuous fun p : S ↦ p.1.1.1 :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

private lemma contPointB {α : Ordinal} {S : Set (pointClosed (Set.Iio α))} :
    Continuous fun p : S ↦ p.1.1.2 :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

private noncomputable def ordPhiL {α : Ordinal}
    (φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α))
    (p : ↥(ordLeft α)) : VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α) :=
  φ ⟨(p.1.1.1, ordMin α p.1.1.2),
    mem_ordT2d_iff.mpr (mem_ordLeft_iff.mp p.2 _ (ordMin_mem _))⟩

private lemma continuous_ordPhiL {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : Continuous φ) : Continuous (ordPhiL φ) :=
  hφ.comp <| Continuous.subtype_mk
    (contPointX.prodMk ((continuous_ordMin α).comp contPointB))
    fun p ↦ mem_ordT2d_iff.mpr (mem_ordLeft_iff.mp p.2 _ (ordMin_mem _))

private lemma ordPhiL_spec {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordLeft α)) :
    ((ordPhiL φ p).1 : Set (Set.Iio α)) ∪ (ordPhiL φ p).2 = Set.univ ∧
      p.1.1.1 ∉ (ordPhiL φ p).1 ∧ Disjoint (p.1.1.2 : Set (Set.Iio α)) (ordPhiL φ p).2 ∧
      IsLowerSet ((ordPhiL φ p).2 : Set (Set.Iio α)) ∧
      ordMin α p.1.1.2 ∉ ((ordPhiL φ p).2 : Set (Set.Iio α)) := by
  let q : OrdT2d α :=
    ⟨(p.1.1.1, ordMin α p.1.1.2), mem_ordT2d_iff.mpr (mem_ordLeft_iff.mp p.2 _ (ordMin_mem _))⟩
  obtain ⟨hcov, hx1, hm2, -, hlow⟩ := hφ q
  refine ⟨hcov, hx1, Set.disjoint_left.mpr fun b hbB hb2 ↦ ?_, hlow, hm2⟩
  exact hm2 (hlow (ordMin_le p.1.1.2 hbB) hb2)

private noncomputable def ordRightMax {α : Ordinal} (p : ↥(ordRight α)) : Set.Iio α :=
  ⟨(ordSup α p.1.1.2).1, (ordSup_lt_of_mem_ordRight p.2).trans p.1.1.1.2⟩

private lemma continuous_ordRightMax {α : Ordinal} : Continuous (ordRightMax (α := α)) :=
  Continuous.subtype_mk
    (continuous_subtype_val.comp ((continuous_ordSup α).comp contPointB)) _

private noncomputable def ordPhiR {α : Ordinal}
    (φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α))
    (p : ↥(ordRight α)) : VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α) :=
  let res :=
    φ ⟨(ordRightMax p, p.1.1.1),
      mem_ordT2d_iff.mpr (Subtype.coe_lt_coe.mp (ordSup_lt_of_mem_ordRight p.2))⟩
  (res.2, res.1)

private lemma continuous_ordPhiR {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : Continuous φ) : Continuous (ordPhiR φ) :=
  (continuous_snd.prodMk continuous_fst).comp <|
    hφ.comp <| Continuous.subtype_mk (continuous_ordRightMax.prodMk contPointX)
      fun p ↦ mem_ordT2d_iff.mpr (Subtype.coe_lt_coe.mp (ordSup_lt_of_mem_ordRight p.2))

private lemma ordPhiR_spec {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordRight α)) :
    ((ordPhiR φ p).1 : Set (Set.Iio α)) ∪ (ordPhiR φ p).2 = Set.univ ∧
      p.1.1.1 ∉ (ordPhiR φ p).1 ∧ Disjoint (p.1.1.2 : Set (Set.Iio α)) (ordPhiR φ p).2 ∧
      IsUpperSet ((ordPhiR φ p).2 : Set (Set.Iio α)) := by
  let q : OrdT2d α :=
    ⟨(ordRightMax p, p.1.1.1),
      mem_ordT2d_iff.mpr (Subtype.coe_lt_coe.mp (ordSup_lt_of_mem_ordRight p.2))⟩
  obtain ⟨hcov, hm1, hx2, hupp, -⟩ := hφ q
  refine ⟨(Set.union_comm _ _).trans hcov, hx2, Set.disjoint_left.mpr fun b hbB hb2 ↦ ?_, hupp⟩
  exact hm1 (hupp (Subtype.coe_le_coe.mp (le_ordSup p.1.1.2 hbB)) hb2)

private noncomputable def ordMidCutL {α : Ordinal} (p : ↥(ordMid α)) : ↥(ordLeft α) :=
  ordCutLeft α ⟨p.1, Or.inl p.2⟩

private noncomputable def ordMidCutR {α : Ordinal} (p : ↥(ordMid α)) : ↥(ordRight α) :=
  ordCutRight α ⟨p.1, Or.inl p.2⟩

private lemma continuous_ordMidCutL {α : Ordinal} : Continuous (ordMidCutL (α := α)) :=
  (continuous_ordCutLeft α).comp (continuous_subtype_val.subtype_mk _)

private lemma continuous_ordMidCutR {α : Ordinal} : Continuous (ordMidCutR (α := α)) :=
  (continuous_ordCutRight α).comp (continuous_subtype_val.subtype_mk _)

private lemma ordPhiM_minR_le_maxL {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordMid α)) :
    ordMin α (ordPhiR φ (ordMidCutR p)).2 ≤
      (⟨(ordSup α (ordPhiL φ (ordMidCutL p)).2).1,
        (ordSup_lt_of_isLowerSet (ordPhiL_spec hφ (ordMidCutL p)).2.2.2.1
          (ordPhiL_spec hφ (ordMidCutL p)).2.2.2.2).trans
          (ordMin α (ordMidCutL p).1.1.2).2⟩ : Set.Iio α) := by
  have hL := ordPhiL_spec hφ (ordMidCutL p)
  have hR := ordPhiR_spec hφ (ordMidCutR p)
  have hxL : p.1.1.1 ∈ ((ordPhiL φ (ordMidCutL p)).2 : Set (Set.Iio α)) :=
    ((Set.mem_union _ _ _).mp (hL.1 ▸ Set.mem_univ _)).resolve_left
      (ordCutLeft_fst ⟨p.1, Or.inl p.2⟩ ▸ hL.2.1)
  have hxR : p.1.1.1 ∈ ((ordPhiR φ (ordMidCutR p)).2 : Set (Set.Iio α)) :=
    ((Set.mem_union _ _ _).mp (hR.1 ▸ Set.mem_univ _)).resolve_left
      (ordCutRight_fst ⟨p.1, Or.inl p.2⟩ ▸ hR.2.1)
  exact (ordMin_le _ hxR).trans (Subtype.coe_le_coe.mp (le_ordSup _ hxL))

private noncomputable def ordPhiM {α : Ordinal}
    (φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α))
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordMid α)) : VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α) :=
  let L := ordPhiL φ (ordMidCutL p)
  let R := ordPhiR φ (ordMidCutR p)
  let hL := ordPhiL_spec hφ (ordMidCutL p)
  let hmax_lt : (ordSup α L.2).1 < α :=
    (ordSup_lt_of_isLowerSet hL.2.2.2.1 hL.2.2.2.2).trans (ordMin α (ordMidCutL p).1.1.2).2
  let maxL : Set.Iio α := ⟨(ordSup α L.2).1, hmax_lt⟩
  let minR : Set.Iio α := ordMin α R.2
  (L.1 ⊔ R.1, ordIcc α ⟨(minR, maxL), mem_ordUpperDom_iff.mpr (ordPhiM_minR_le_maxL hφ p)⟩)

private lemma coe_ordPhiM_snd {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordMid α)) :
    ((ordPhiM φ hφ p).2 : Set (Set.Iio α)) =
      ((ordPhiL φ (ordMidCutL p)).2 : Set (Set.Iio α)) ∩
        ((ordPhiR φ (ordMidCutR p)).2 : Set (Set.Iio α)) := by
  let L := ordPhiL φ (ordMidCutL p)
  let R := ordPhiR φ (ordMidCutR p)
  let hL := ordPhiL_spec hφ (ordMidCutL p)
  let hR := ordPhiR_spec hφ (ordMidCutR p)
  let hmax_lt : (ordSup α L.2).1 < α :=
    (ordSup_lt_of_isLowerSet hL.2.2.2.1 hL.2.2.2.2).trans (ordMin α (ordMidCutL p).1.1.2).2
  have hLeq : L.2 = closedIic ⟨(ordSup α L.2).1, hmax_lt⟩ :=
    eq_closedIic_of_isLowerSet hL.2.2.2.1 hmax_lt
  have hReq : R.2 = closedIci (ordMin α R.2) :=
    eq_closedIci_of_isUpperSet hR.2.2.2
  ext z
  simp only [ordPhiM, coe_ordIcc, Set.mem_Icc, Set.mem_inter_iff]
  exact ⟨fun ⟨hzR, hzL⟩ ↦ ⟨hLeq ▸ mem_closedIic_iff.mpr hzL, hReq ▸ mem_closedIci_iff.mpr hzR⟩,
    fun ⟨hzL, hzR⟩ ↦ ⟨ordMin_le R.2 hzR, Subtype.coe_le_coe.mp (le_ordSup L.2 hzL)⟩⟩

private lemma continuous_ordPhiM {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ_cont : Continuous φ)
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α))) :
    Continuous (ordPhiM φ hφ) := by
  have hL_cont : Continuous fun p : ↥(ordMid α) ↦ ordPhiL φ (ordMidCutL p) :=
    (continuous_ordPhiL hφ_cont).comp continuous_ordMidCutL
  have hR_cont : Continuous fun p : ↥(ordMid α) ↦ ordPhiR φ (ordMidCutR p) :=
    (continuous_ordPhiR hφ_cont).comp continuous_ordMidCutR
  have h1 : Continuous fun p : ↥(ordMid α) ↦ (ordPhiM φ hφ p).1 :=
    (continuous_fst.comp hL_cont).sup (continuous_fst.comp hR_cont)
  have hminR : Continuous fun p : ↥(ordMid α) ↦ ordMin α (ordPhiR φ (ordMidCutR p)).2 :=
    (continuous_ordMin α).comp (continuous_snd.comp hR_cont)
  have hmaxL : Continuous fun p : ↥(ordMid α) ↦
      (⟨(ordSup α (ordPhiL φ (ordMidCutL p)).2).1,
        ((ordSup_lt_of_isLowerSet (ordPhiL_spec hφ (ordMidCutL p)).2.2.2.1
          (ordPhiL_spec hφ (ordMidCutL p)).2.2.2.2).trans
          (ordMin α (ordMidCutL p).1.1.2).2)⟩ : Set.Iio α) :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp ((continuous_ordSup α).comp (continuous_snd.comp hL_cont))) _
  have h2 : Continuous fun p : ↥(ordMid α) ↦ (ordPhiM φ hφ p).2 :=
    (continuous_ordIcc α).comp
      (Continuous.subtype_mk (hminR.prodMk hmaxL) fun p ↦
        mem_ordUpperDom_iff.mpr (ordPhiM_minR_le_maxL hφ p))
  exact h1.prodMk h2

private lemma ordPhiM_spec {α : Ordinal}
    {φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ : ∀ p : OrdT2d α,
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
        p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
        IsLowerSet ((φ p).2 : Set (Set.Iio α)))
    (p : ↥(ordMid α)) :
    ((ordPhiM φ hφ p).1 : Set (Set.Iio α)) ∪ (ordPhiM φ hφ p).2 = Set.univ ∧
      p.1.1.1 ∉ (ordPhiM φ hφ p).1 ∧ Disjoint (p.1.1.2 : Set (Set.Iio α)) (ordPhiM φ hφ p).2 := by
  have hL := ordPhiL_spec hφ (ordMidCutL p)
  have hR := ordPhiR_spec hφ (ordMidCutR p)
  have h2 : ((ordPhiM φ hφ p).2 : Set (Set.Iio α)) =
      ((ordPhiL φ (ordMidCutL p)).2 : Set (Set.Iio α)) ∩
        ((ordPhiR φ (ordMidCutR p)).2 : Set (Set.Iio α)) := coe_ordPhiM_snd hφ p
  have h1 : ((ordPhiM φ hφ p).1 : Set (Set.Iio α)) =
      ((ordPhiL φ (ordMidCutL p)).1 : Set (Set.Iio α)) ∪
        ((ordPhiR φ (ordMidCutR p)).1 : Set (Set.Iio α)) :=
    VietorisCloseds.coe_sup _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hzL := (Set.mem_union _ _ _).mp (hL.1 ▸ Set.mem_univ z)
    have hzR := (Set.mem_union _ _ _).mp (hR.1 ▸ Set.mem_univ z)
    tauto
  · change p.1.1.1 ∉ ((ordPhiM φ hφ p).1 : Set (Set.Iio α))
    rw [h1, Set.mem_union]
    rintro (hxL | hxR)
    · exact (ordCutLeft_fst ⟨p.1, Or.inl p.2⟩ ▸ hL.2.1) hxL
    · exact (ordCutRight_fst ⟨p.1, Or.inl p.2⟩ ▸ hR.2.1) hxR
  · rw [h2, Set.disjoint_left]
    rintro b hbB ⟨hbL, hbR⟩
    rcases lt_or_gt_of_ne
        (show b ≠ p.1.1.1 from by rintro rfl; exact mem_pointClosed_iff.mp p.1.2 hbB) with
        hbx | hxb
    · have hb_cut : b ∈ ((ordMidCutR p).1.1.2 : Set (Set.Iio α)) := by
        change b ∈ ((ordCutRight α ⟨p.1, Or.inl p.2⟩).1.1.2 : Set (Set.Iio α))
        rw [coe_ordCutRight_snd]
        exact ⟨hbB, hbx.le⟩
      exact Set.disjoint_left.mp hR.2.2.1 hb_cut hbR
    · have hb_cut : b ∈ ((ordMidCutL p).1.1.2 : Set (Set.Iio α)) := by
        change b ∈ ((ordCutLeft α ⟨p.1, Or.inl p.2⟩).1.1.2 : Set (Set.Iio α))
        rw [coe_ordCutLeft_snd]
        exact ⟨hbB, hxb.le⟩
      exact Set.disjoint_left.mp hL.2.2.1 hb_cut hbL

/-- Example `countable-ordinal`: every countable ordinal space `Set.Iio α` is $CT_3$. -/
theorem ct3Space_countable_ordinal (α : Ordinal) (hα : Ordinal.card α ≤ ℵ₀) :
    CT3Space (Set.Iio α) := by
  classical
  obtain ⟨φ, hφ_cont, hφ_spec⟩ := exists_continuous_ordT2_ct2Map α hα
  let ψ : pointClosed (Set.Iio α) →
      VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α) := fun p ↦
    if hL : p ∈ ordLeft α then ordPhiL φ ⟨p, hL⟩
    else if hR : p ∈ ordRight α then ordPhiR φ ⟨p, hR⟩
    else ordPhiM φ hφ_spec ⟨p, by rw [ordMid_def]; exact fun h ↦ h.elim hL hR⟩
  refine (ct3Space_iff_pointClosed (Set.Iio α)).mpr
    ⟨ψ, isCT3MapPoint_iff.mpr ⟨continuous_iff_continuousAt.mpr fun p₀ ↦ ?_, fun p ↦ ?_⟩⟩
  · by_cases hL₀ : p₀ ∈ ordLeft α
    · exact continuousAt_of_open_eq (isOpen_ordLeft α) hL₀ (ordPhiL φ)
        (continuous_ordPhiL hφ_cont) fun p ↦ dite_eq_left p.2
    · by_cases hR₀ : p₀ ∈ ordRight α
      · refine continuousAt_of_open_eq (isOpen_ordRight α) hR₀ (ordPhiR φ)
          (continuous_ordPhiR hφ_cont) fun p ↦ ?_
        dsimp only [ψ]
        rw [dite_eq_right ((disjoint_ordLeft_ordRight α).notMem_of_mem_right p.2),
          dite_eq_left p.2]
      · have hM₀ : p₀ ∈ ordMid α := by rw [ordMid_def]; exact fun h ↦ h.elim hL₀ hR₀
        refine continuousAt_of_open_eq (isOpen_ordMid α) hM₀ (ordPhiM φ hφ_spec)
          (continuous_ordPhiM hφ_cont hφ_spec) fun p ↦ ?_
        dsimp only [ψ]
        have hp' : p.1 ∈ (ordLeft α ∪ ordRight α)ᶜ := ordMid_def α ▸ p.2
        rw [dite_eq_right (fun h ↦ hp' (Or.inl h)), dite_eq_right (fun h ↦ hp' (Or.inr h))]
  · dsimp only [ψ]
    split_ifs with hL hR
    · have hs := ordPhiL_spec hφ_spec ⟨p, hL⟩
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · have hs := ordPhiR_spec hφ_spec ⟨p, hR⟩
      exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · exact ordPhiM_spec hφ_spec ⟨p, by rw [ordMid_def]; exact fun h ↦ h.elim hL hR⟩

end CountableOrdinal

/-! ### Countable Successor Ordinals are $CT_4$ (`successive-ordinal-T4`) -/

section SuccessorOrdinalT4

/-- Example `successive-ordinal-T4`: every countable successor ordinal space `Set.Iio (α + 1)` is
$CT_4$. -/
theorem ct4Space_countable_succ_ordinal (α : Ordinal) (hα : Ordinal.card (α + 1) ≤ ℵ₀) :
    CT4Space (Set.Iio (α + 1)) := by
  have heq : Set.Iio (α + 1) = Set.Icc (0 : Ordinal) α :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨zero_le, Order.lt_add_one_iff.mp h⟩,
      fun h ↦ Order.lt_add_one_iff.mpr h.2⟩
  have : CompactSpace (Set.Iio (α + 1)) :=
    isCompact_iff_compactSpace.mp (heq ▸ isCompact_Icc)
  have : Countable (Set.Iio (α + 1)) :=
    Ordinal.ToType.mk.toEquiv.countable_iff.mpr
      (Cardinal.mk_le_aleph0_iff.mp (Cardinal.mk_toType (α + 1) ▸ hα))
  let m : MetricSpace (Set.Iio (α + 1)) :=
    TopologicalSpace.metrizableSpaceMetric (Set.Iio (α + 1))
  exact @ct4Space_of_compact_zeroDimensional_metric (Set.Iio (α + 1)) m
    (inferInstance : CompactSpace (Set.Iio (α + 1)))
    (inferInstance : ZeroDimensionalSpace (Set.Iio (α + 1)))

end SuccessorOrdinalT4

/-! ### Fodor's Pressing-Down Lemma (`Fodor`) -/

section FodorLemma

private lemma cof_Iio_ne_aleph0_of_regular.{u} {α : Ordinal.{u}} (hreg : α.cof.ord = α)
    (hunc : Ordinal.omega0 < α) : Order.cof (Set.Iio α) ≠ ℵ₀ := by
  intro h
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_aleph0.{u + 1, u}] at h
  have hgt : (ℵ₀ : Cardinal.{u}) < α.cof :=
    Cardinal.ord_lt_ord.mp (by rw [Cardinal.ord_aleph0, hreg]; exact hunc)
  exact hgt.ne' (Cardinal.lift_inj.mp h)

/-- Counterexample showing that Lemma `Fodor` (`Axioms-of-contiuous-separation_2.tex:1453-1457`)
fails without uncountability ($\alpha > \omega_0$): $\omega_0$ is regular
($\mathrm{cof}(\omega_0) = \omega_0$), yet the regressive map $\xi \mapsto \xi - 1$ on
$\omega_0 \setminus \{0\}$ has no stationary constant fiber. -/
theorem not_fodor_pressing_down_omega0 :
    Ordinal.omega0.cof.ord = Ordinal.omega0 ∧
      ∃ r : Set.Iio Ordinal.omega0 → Set.Iio Ordinal.omega0,
        (∀ ξ : Set.Iio Ordinal.omega0, 0 < ξ.1 → r ξ < ξ) ∧
        ¬ ∃ (S : Set (Set.Iio Ordinal.omega0)) (γ : Set.Iio Ordinal.omega0),
          IsStationary S ∧ ∀ s ∈ S, 0 < s.1 ∧ r s = γ := by
  refine ⟨by rw [Ordinal.cof_omega0, Cardinal.ord_aleph0], ?_⟩
  let r : Set.Iio Ordinal.omega0 → Set.Iio Ordinal.omega0 := fun ξ ↦
    ⟨(((Ordinal.lt_omega0.mp ξ.2).choose - 1 : ℕ) : Ordinal), Ordinal.lt_omega0.mpr ⟨_, rfl⟩⟩
  refine ⟨r, fun ξ hξ ↦ ?_, ?_⟩
  · set n := (Ordinal.lt_omega0.mp ξ.2).choose
    have hn : ξ.1 = n := (Ordinal.lt_omega0.mp ξ.2).choose_spec
    have hn_pos : 0 < n := by
      have : (0 : Ordinal) < (n : Ordinal) := hn ▸ hξ
      exact_mod_cast this
    change (((n - 1 : ℕ) : Ordinal) < ξ.1)
    rw [hn]
    exact_mod_cast Nat.sub_lt hn_pos zero_lt_one
  · rintro ⟨S, γ, hS_stat, hS⟩
    set m := (Ordinal.lt_omega0.mp γ.2).choose
    have hm : γ.1 = m := (Ordinal.lt_omega0.mp γ.2).choose_spec
    let c : Set.Iio Ordinal.omega0 := ⟨((m + 2 : ℕ) : Ordinal), Ordinal.lt_omega0.mpr ⟨_, rfl⟩⟩
    have hc_club : IsClub (Set.Ici c) := by
      refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne a ha ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨x, hx⟩ := htne
        exact (ht hx).trans (ha.1 hx)
      · exact ⟨max a c, le_max_right a c, le_max_left a c⟩
    obtain ⟨s, hsS, hsc⟩ := hS_stat hc_club
    obtain ⟨hs_pos, hsr⟩ := hS s hsS
    set n := (Ordinal.lt_omega0.mp s.2).choose
    have hn : s.1 = n := (Ordinal.lt_omega0.mp s.2).choose_spec
    have hn_pos : 0 < n := by
      have : (0 : Ordinal) < (n : Ordinal) := hn ▸ hs_pos
      exact_mod_cast this
    have hsub : ((n - 1 : ℕ) : Ordinal) = (m : Ordinal) := by
      have := congrArg Subtype.val hsr
      simpa only [r, hm] using this
    have hsub_nat : n - 1 = m := by exact_mod_cast hsub
    have hle : ((m + 2 : ℕ) : Ordinal) ≤ (n : Ordinal) := by
      have : c.1 ≤ s.1 := hsc
      simpa only [c, hn] using this
    have hle_nat : m + 2 ≤ n := by exact_mod_cast hle
    omega

/-- Lemma `Fodor`: Fodor's pressing-down lemma for uncountable regular ordinals $\alpha$
($\mathrm{cof}(\alpha) = \alpha > \omega_0$). -/
theorem fodor_pressing_down {α : Ordinal} (hreg : α.cof.ord = α) (hunc : Ordinal.omega0 < α)
    {r : Set.Iio α → Set.Iio α} (hr : ∀ ξ : Set.Iio α, 0 < ξ.1 → r ξ < ξ) :
    ∃ (S : Set (Set.Iio α)) (γ : Set.Iio α),
      IsStationary S ∧ ∀ s ∈ S, 0 < s.1 ∧ r s = γ := by
  have : Nonempty (Set.Iio α) := ⟨⟨0, Ordinal.omega0_pos.trans hunc⟩⟩
  have : IsRegularCardinalOrder (Set.Iio α) :=
    ⟨by rw [Ordinal.type_lt_Iio, Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_ord, hreg]⟩
  have hcof_ne : Order.cof (Set.Iio α) ≠ ℵ₀ := cof_Iio_ne_aleph0_of_regular hreg hunc
  have hJ : (Order.nonstationaryIdeal (Set.Iio α) hcof_ne).IsFineNormal :=
    Order.isFineNormal_nonstationaryIdeal hcof_ne
  let one : Set.Iio α := ⟨1, Ordinal.one_lt_omega0.trans hunc⟩
  let S₀ : Set (Set.Iio α) := Set.Ici one
  have hS₀_iff : ∀ ξ : Set.Iio α, ξ ∈ S₀ ↔ 0 < ξ.1 := fun ξ ↦ by
    change (1 : Ordinal) ≤ ξ.1 ↔ 0 < ξ.1
    rw [← zero_add (1 : Ordinal), ← Order.succ_eq_add_one, Order.succ_le_iff]
  have hS₀_notMem : S₀ ∉ Order.nonstationaryIdeal (Set.Iio α) hcof_ne := fun hmem ↦
    hJ.univ_notMem ((Set.union_compl_self (Set.Ici one)) ▸
      (Order.nonstationaryIdeal (Set.Iio α) hcof_ne).sup_mem hmem (hJ.compl_Ici_mem one))
  have hregOn : Set.IsRegressiveOn r S₀ := fun ξ hξ ↦ hr ξ ((hS₀_iff ξ).mp hξ)
  obtain ⟨γ, hγ⟩ := hJ.isNormal.exists_notMem_fiber_of_isRegressiveOn hS₀_notMem hregOn
  refine ⟨{ξ ∈ S₀ | r ξ = γ}, γ,
    (Order.notMem_nonstationaryIdeal_iff_isStationary hcof_ne).mp hγ,
    fun s hs ↦ ⟨(hS₀_iff s).mp hs.1, hs.2⟩⟩

/-- Specialization of Fodor's pressing-down lemma to $\omega_1 = \aleph_1.\mathrm{ord}$. -/
theorem fodor_pressing_down_aleph_one
    {r : Set.Iio (ℵ₁ : Cardinal).ord → Set.Iio (ℵ₁ : Cardinal).ord}
    (hr : ∀ ξ : Set.Iio (ℵ₁ : Cardinal).ord, 0 < ξ.1 → r ξ < ξ) :
    ∃ (S : Set (Set.Iio (ℵ₁ : Cardinal).ord)) (γ : Set.Iio (ℵ₁ : Cardinal).ord),
      IsStationary S ∧ ∀ s ∈ S, 0 < s.1 ∧ r s = γ :=
  fodor_pressing_down (congrArg Cardinal.ord Cardinal.isRegular_aleph_one.cof_ord)
    (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one) hr

end FodorLemma

/-! ### Uncountable Ordinals are Not $CT_2$ (`omega1`) -/

section UncountableOrdinalNotCT2

private lemma aleph_one_ord_le_of_not_countable {α : Ordinal} (hα : ¬ Countable (Set.Iio α)) :
    (ℵ₁ : Cardinal).ord ≤ α := by
  have hcard : ℵ₀ < Ordinal.card α := by
    by_contra! hle
    exact hα (Ordinal.ToType.mk.toEquiv.countable_iff.mpr
      (Cardinal.mk_le_aleph0_iff.mp (Cardinal.mk_toType α ▸ hle)))
  have hle_succ : (ℵ₁ : Cardinal) ≤ Ordinal.card α := by
    rw [← Cardinal.succ_aleph0, Order.succ_le_iff]
    exact hcard
  exact (Cardinal.ord_le_ord.mpr hle_succ).trans (Cardinal.ord_card_le α)

private lemma isClub_isSuccLimit_Iio_aleph_one.{u} :
    IsClub {ξ : Set.Iio (ℵ₁ : Cardinal.{u}).ord | Order.IsSuccLimit ξ.1} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne a ha ↦ ?_, fun a ↦ ?_⟩
  · rcases Ordinal.zero_or_succ_or_isSuccLimit a.1 with h0 | ⟨b, hb⟩ | hlim
    · obtain ⟨x, hx⟩ := htne
      exact absurd h0 ((ht hx).bot_lt.trans_le (ha.1 hx)).ne'
    · have hba : (⟨b, (Order.lt_succ b).trans (hb ▸ a.2)⟩ :
          Set.Iio (ℵ₁ : Cardinal.{u}).ord) < a :=
        Subtype.coe_lt_coe.mp ((Order.lt_succ b).trans_eq hb)
      have hex : ∃ x ∈ t, (⟨b, (Order.lt_succ b).trans (hb ▸ a.2)⟩ :
          Set.Iio (ℵ₁ : Cardinal.{u}).ord) < x := by
        by_contra! hle
        exact hba.not_ge (ha.2 hle)
      obtain ⟨x, hx, hbx⟩ := hex
      have hxb_eq : x.1 = Order.succ b :=
        le_antisymm (hb ▸ ha.1 hx) (Order.succ_le_iff.mpr hbx)
      exact absurd (hxb_eq ▸ ht hx) (Order.not_isSuccLimit_succ b)
    · exact hlim
  · have hlt : a.1 + Ordinal.omega0 < (ℵ₁ : Cardinal.{u}).ord := by
      rw [Cardinal.lt_ord, Ordinal.card_add, Ordinal.card_omega0]
      exact Cardinal.add_lt_of_lt Cardinal.aleph0_lt_aleph_one.le
        (Cardinal.lt_ord.mp a.2) Cardinal.aleph0_lt_aleph_one
    exact ⟨⟨a.1 + Ordinal.omega0, hlt⟩,
      Ordinal.isSuccLimit_add a.1 Ordinal.isSuccLimit_omega0, Subtype.coe_le_coe.mp le_self_add⟩

private lemma exists_pressing_down_at_limit {α : Ordinal}
    (hω₁_le : (ℵ₁ : Cardinal).ord ≤ α)
    {φ : offDiag (Set.Iio α) → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α)}
    (hφ_cont : Continuous φ)
    (hφ_spec : ∀ p : offDiag (Set.Iio α),
      ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧ p.1.2 ∉ (φ p).2)
    (l : Set.Iio (ℵ₁ : Cardinal).ord) (hl : Order.IsSuccLimit l.1) :
    ∃ μ < l, ∀ z : Set.Iio (ℵ₁ : Cardinal).ord, μ < z → z ≤ l →
      ∀ hne : (⟨z.1, z.2.trans_le hω₁_le⟩ : Set.Iio α) ≠
        ⟨l.1 + 1, (Order.IsSuccLimit.add_one_lt
          (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le) l.2).trans_le hω₁_le⟩,
      (⟨l.1, l.2.trans_le hω₁_le⟩ : Set.Iio α) ∈
        ((φ ⟨(⟨z.1, z.2.trans_le hω₁_le⟩,
          ⟨l.1 + 1, (Order.IsSuccLimit.add_one_lt
            (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le) l.2).trans_le hω₁_le⟩),
          mem_offDiag_iff.mpr hne⟩).2 : Set (Set.Iio α)) := by
  let w1 := (ℵ₁ : Cardinal).ord
  have hw1_lim : Order.IsSuccLimit w1 := Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le
  let ι : Set.Iio w1 → Set.Iio α := fun ξ ↦ ⟨ξ.1, ξ.2.trans_le hω₁_le⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  let l' : Set.Iio w1 := ⟨l.1 + 1, hw1_lim.add_one_lt l.2⟩
  let g : Set.Iic l → offDiag (Set.Iio α) := fun z ↦
    ⟨(ι z.1, ι l'), mem_offDiag_iff.mpr (ne_of_lt
      ((Set.mem_Iic.mp z.2).trans_lt (show l < l' from lt_add_one l.1)))⟩
  have hg_cont : Continuous g :=
    Continuous.subtype_mk ((hι_cont.comp continuous_subtype_val).prodMk continuous_const) _
  let W : Set (Set.Iic l) := (fun z ↦ (φ (g z)).1) ⁻¹' upperOpen ({ι l}ᶜ)
  have hW_open : IsOpen W :=
    (isOpen_upperOpen isClosed_singleton.isOpen_compl).preimage
      (continuous_fst.comp (hφ_cont.comp hg_cont))
  have hvalW_open : IsOpen (Subtype.val '' W : Set (Set.Iio w1)) :=
    (isOpen_Iic_ord l).isOpenEmbedding_subtypeVal.isOpenMap W hW_open
  have hl_mem : l ∈ (Subtype.val '' W : Set (Set.Iio w1)) := by
    refine ⟨⟨l, Set.mem_Iic.mpr le_rfl⟩, ?_, rfl⟩
    simp only [W, Set.mem_preimage, mem_upperOpen_iff, Set.subset_compl_singleton_iff]
    exact (hφ_spec (g ⟨l, Set.mem_Iic.mpr le_rfl⟩)).2.1
  obtain ⟨μ, hμl, hμ_sub⟩ := exists_Ioc_subset_of_isOpen hvalW_open hl_mem hl.bot_lt
  refine ⟨μ, hμl, fun z hμz hzl hne ↦ ?_⟩
  obtain ⟨⟨z', hz'⟩, hz'W, rfl⟩ := hμ_sub ⟨hμz, hzl⟩
  have hnot1 : ι l ∉ ((φ (g ⟨z', hz'⟩)).1 : Set (Set.Iio α)) := by
    simp only [W, Set.mem_preimage, mem_upperOpen_iff, Set.subset_compl_singleton_iff] at hz'W
    exact hz'W
  have hcov : ((φ (g ⟨z', hz'⟩)).1 : Set (Set.Iio α)) ∪ (φ (g ⟨z', hz'⟩)).2 = Set.univ :=
    (hφ_spec (g ⟨z', hz'⟩)).1
  have hmem : ι l ∈ ((φ (g ⟨z', hz'⟩)).2 : Set (Set.Iio α)) :=
    ((Set.mem_union _ _ _).mp (hcov ▸ Set.mem_univ (ι l))).resolve_left hnot1
  exact hmem

/-- Example `omega1`: no uncountable ordinal space `Set.Iio α` is $CT_2$. -/
theorem not_ct2Space_uncountable_ordinal (α : Ordinal) (hα : ¬ Countable (Set.Iio α)) :
    ¬ CT2Space (Set.Iio α) := by
  classical
  intro hct2
  obtain ⟨φ, hφ⟩ := (ct2Space_iff_offDiag (Set.Iio α)).mp hct2
  obtain ⟨hφ_cont, hφ_spec⟩ := isCT2MapOffDiag_iff.mp hφ
  let w1 : Ordinal := (ℵ₁ : Cardinal).ord
  have hw1_le : w1 ≤ α := aleph_one_ord_le_of_not_countable hα
  have hw1_lim : Order.IsSuccLimit w1 := Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le
  let succ₁ : Set.Iio w1 → Set.Iio w1 := fun ξ ↦ ⟨ξ.1 + 1, hw1_lim.add_one_lt ξ.2⟩
  let ι : Set.Iio w1 → Set.Iio α := fun ξ ↦ ⟨ξ.1, ξ.2.trans_le hw1_le⟩
  have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have hlim_step : ∀ l : Set.Iio w1, Order.IsSuccLimit l.1 →
      ∃ μ < l, ∀ z : Set.Iio w1, μ < z → z ≤ l →
        ∀ hne : ι z ≠ ι (succ₁ l),
        ι l ∈ ((φ ⟨(ι z, ι (succ₁ l)), mem_offDiag_iff.mpr hne⟩).2 : Set (Set.Iio α)) :=
    fun l hl ↦ exists_pressing_down_at_limit hw1_le hφ_cont hφ_spec l hl
  have hpred : ∀ ξ : Set.Iio w1, ¬ Order.IsSuccLimit ξ.1 → 0 < ξ.1 →
      ∃ δ : Set.Iio w1, δ < ξ ∧ ξ.1 = δ.1 + 1 := fun ξ hnlim hpos ↦ by
    rcases Ordinal.zero_or_succ_or_isSuccLimit ξ.1 with h0 | ⟨δ, hδ⟩ | hlim
    · exact absurd h0 hpos.ne'
    · exact ⟨⟨δ, (Order.lt_succ δ).trans (hδ ▸ ξ.2)⟩,
        Subtype.coe_lt_coe.mp ((Order.lt_succ δ).trans_eq hδ),
        hδ.symm.trans (Order.succ_eq_add_one δ)⟩
    · exact absurd hlim hnlim
  let r : Set.Iio w1 → Set.Iio w1 := fun ξ ↦
    if hlim : Order.IsSuccLimit ξ.1 then (hlim_step ξ hlim).choose
    else if hpos : 0 < ξ.1 then (hpred ξ hlim hpos).choose
    else ξ
  have hr_reg : ∀ ξ : Set.Iio w1, 0 < ξ.1 → r ξ < ξ := fun ξ hpos ↦ by
    dsimp only [r]
    split_ifs with hlim
    · exact (hlim_step ξ hlim).choose_spec.1
    · exact (hpred ξ hlim hpos).choose_spec.1
  obtain ⟨S, γ, hS_stat, hS_spec⟩ := fodor_pressing_down_aleph_one hr_reg
  let η : Set.Iio w1 := succ₁ γ
  have hcof_ne : Order.cof (Set.Iio w1) ≠ ℵ₀ :=
    cof_Iio_ne_aleph0_of_regular (congrArg Cardinal.ord Cardinal.isRegular_aleph_one.cof_ord)
      (Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr Cardinal.aleph0_lt_aleph_one)
  have hnext : ∀ x : Set.Iio w1, ∃ y : Set.Iio w1, y ∈ S ∧ Order.IsSuccLimit y.1 ∧ x < y := by
    intro x
    have hclub : IsClub ({ξ : Set.Iio w1 | Order.IsSuccLimit ξ.1} ∩ Set.Ici (succ₁ x)) :=
      isClub_isSuccLimit_Iio_aleph_one.inter hcof_ne
        ⟨DirSupClosed.Ici (succ₁ x), IsCofinal.Ici (succ₁ x)⟩
    obtain ⟨y, hyS, hyL, hy_ge⟩ := hS_stat hclub
    exact ⟨y, hyS, hyL, (show x < succ₁ x from lt_add_one x.1).trans_le hy_ge⟩
  let μ : ℕ → Set.Iio w1 := Nat.rec (hnext η).choose fun _ prev ↦ (hnext prev).choose
  have hμ_mem : ∀ n, μ n ∈ S := fun n ↦ by
    induction n with
    | zero => exact (hnext η).choose_spec.1
    | succ k _ => exact (hnext (μ k)).choose_spec.1
  have hμ_lim : ∀ n, Order.IsSuccLimit (μ n).1 := fun n ↦ by
    induction n with
    | zero => exact (hnext η).choose_spec.2.1
    | succ k _ => exact (hnext (μ k)).choose_spec.2.1
  have hμ_strict : StrictMono μ := strictMono_nat_of_lt_succ fun k ↦ (hnext (μ k)).choose_spec.2.2
  have hη_lt_μ : ∀ n, η < μ n := fun n ↦ by
    induction n with
    | zero => exact (hnext η).choose_spec.2.2
    | succ k ih => exact ih.trans (hμ_strict k.lt_succ_self)
  have hm_lt : (⨆ n : ℕ, (μ n).1) < w1 := by
    refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun n ↦ (μ n).2
    simp [w1]
  let m : Set.Iio w1 := ⟨⨆ n : ℕ, (μ n).1, hm_lt⟩
  have hμ_lt_m : ∀ n, μ n < m := fun n ↦
    (hμ_strict n.lt_succ_self).trans_le (Ordinal.le_iSup (fun k ↦ (μ k).1) (n + 1))
  have hsucc_lt_m : ∀ n, succ₁ (μ n) < m := fun n ↦
    (show succ₁ (μ n) ≤ μ (n + 1) from
      Order.add_one_le_of_lt (Subtype.coe_lt_coe.mpr (hμ_strict n.lt_succ_self))).trans_lt
      (hμ_lt_m (n + 1))
  have hη_lt_m : η < m := (hη_lt_μ 0).trans (hμ_lt_m 0)
  have hμ_tend : Tendsto μ atTop (𝓝 m) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦
      Filter.Eventually.of_forall fun n ↦ (hμ_lt_m n).trans hb⟩
    obtain ⟨N, hN⟩ := Ordinal.lt_iSup_iff.mp ha
    exact eventually_atTop.mpr ⟨N, fun n hn ↦
      (Subtype.coe_lt_coe.mp hN).trans_le (hμ_strict.monotone hn)⟩
  have hsucc_tend : Tendsto (fun n ↦ succ₁ (μ n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hμ_tend tendsto_const_nhds
      (fun n ↦ (show μ n < succ₁ (μ n) from lt_add_one (μ n).1).le)
      fun n ↦ (hsucc_lt_m n).le
  have hιμ_tend : Tendsto (fun n ↦ ι (μ n)) atTop (𝓝 (ι m)) :=
    hι_cont.continuousAt.tendsto.comp hμ_tend
  have hιsucc_tend : Tendsto (fun n ↦ ι (succ₁ (μ n))) atTop (𝓝 (ι m)) :=
    hι_cont.continuousAt.tendsto.comp hsucc_tend
  let q₀ : offDiag (Set.Iio α) := ⟨(ι η, ι m), mem_offDiag_iff.mpr (ne_of_lt hη_lt_m)⟩
  let q : ℕ → offDiag (Set.Iio α) := fun n ↦
    ⟨(ι η, ι (succ₁ (μ n))),
      mem_offDiag_iff.mpr (ne_of_lt ((hη_lt_μ n).trans (show μ n < succ₁ (μ n) from
        lt_add_one (μ n).1)))⟩
  have hq_tend : Tendsto q atTop (𝓝 q₀) :=
    tendsto_subtype_rng.mpr (tendsto_const_nhds.prodMk_nhds hιsucc_tend)
  have hφ2_tend : Tendsto (fun n ↦ (φ (q n)).2) atTop (𝓝 (φ q₀).2) :=
    (continuous_snd.comp hφ_cont).continuousAt.tendsto.comp hq_tend
  have hm_not2 : ι m ∉ ((φ q₀).2 : Set (Set.Iio α)) := (hφ_spec q₀).2.2
  have hm_pos : 0 < (ι m).1 := zero_le.trans_lt (hμ_lt_m 0)
  obtain ⟨z, hzm, hz_sub⟩ := exists_Ioc_subset_of_isOpen (φ q₀).2.isClosed.isOpen_compl hm_not2
    hm_pos
  let V : Set (Set.Iio α) := Set.Ioc z (ι m)
  have hV_clopen : IsClopen V :=
    (by simp [V, Set.compl_Iic, Set.Ioi_inter_Iic] : V = (Set.Iic z)ᶜ ∩ Set.Iic (ι m)) ▸
      (isClopen_Iic_ord z).compl.inter (isClopen_Iic_ord (ι m))
  have hφ2_sub : ((φ q₀).2 : Set (Set.Iio α)) ⊆ Vᶜ :=
    Set.subset_compl_comm.mp hz_sub
  have hev_sub : ∀ᶠ n in atTop, ((φ (q n)).2 : Set (Set.Iio α)) ⊆ Vᶜ := by
    have hmem : (φ q₀).2 ∈ upperOpen Vᶜ := mem_upperOpen_iff.mpr hφ2_sub
    filter_upwards [hφ2_tend.eventually
      ((isOpen_upperOpen hV_clopen.isClosed.isOpen_compl).mem_nhds hmem)] with n hn
    exact mem_upperOpen_iff.mp hn
  have hev_inV : ∀ᶠ n in atTop, ι (μ n) ∈ V := by
    filter_upwards [hιμ_tend.eventually (isOpen_Ioi.mem_nhds hzm)] with n hn
    exact ⟨hn, (hμ_lt_m n).le⟩
  obtain ⟨N, hN_sub, hN_V⟩ := (hev_sub.and hev_inV).exists
  have hγ_eq : r (μ N) = γ := (hS_spec (μ N) (hμ_mem N)).2
  have hr_eq : r (μ N) = (hlim_step (μ N) (hμ_lim N)).choose := by
    dsimp only [r]
    exact dite_eq_left (hμ_lim N)
  have hchoose_lt_η : (hlim_step (μ N) (hμ_lim N)).choose < η := by
    rw [← hr_eq, hγ_eq]
    exact show γ < η from lt_add_one γ.1
  have hη_ne_N : ι η ≠ ι (succ₁ (μ N)) :=
    ne_of_lt ((hη_lt_μ N).trans (show μ N < succ₁ (μ N) from lt_add_one (μ N).1))
  have hμN_mem2 : ι (μ N) ∈ ((φ (q N)).2 : Set (Set.Iio α)) :=
    (hlim_step (μ N) (hμ_lim N)).choose_spec.2 η hchoose_lt_η (hη_lt_μ N).le hη_ne_N
  exact hN_sub hμN_mem2 hN_V

end UncountableOrdinalNotCT2

end Papers.arxiv_2608_13086
