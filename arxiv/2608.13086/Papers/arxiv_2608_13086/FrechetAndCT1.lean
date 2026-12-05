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
public import PaperLib.Topology.TopologicalSpace.Sequences.FrechetUrysohn
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.Topology.Metrizable.Basic

import Papers.arxiv_2608_13086.Basic
import Papers.arxiv_2608_13086.CT2NotCT3
import Papers.arxiv_2608_13086.MetricCT3Spaces
import Papers.arxiv_2608_13086.OrdinalSpaces
import Papers.arxiv_2608_13086.OrdinalVietoris
import PaperLib.Topology.Hyperspace.VietorisCloseds
import PaperLib.Topology.Metrizable.ProductWeight
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# The $\omega_1$ Weight-Density Remark and Strict Fréchet–Urysohn Property of $CT_3$-Spaces

This module formalizes results from Sections 4–5 of Yang and Wu ("Axioms of Continuous
Separation", `arXiv:2608.13086`):

- Remark following Theorem `metric+one-noniso-be-CT3` (L826–829): a countable $T_1$-space with a
  unique non-isolated point is $CT_3$ if and only if it is metrizable
  (`ct3Space_iff_metrizableSpace_of_countable_unique_nonIsolated`).
- Remark following Theorem `CT3-imp-second` (L898): every subspace $Y$ of the first uncountable
  ordinal $\omega_1$ satisfies $w(Y) = d(Y)$, yet $\omega_1$ is not $CT_3$, refuting the converse
  of the first part of Theorem `CT3-imp-second`
  (`ordinal_omega1_weight_eq_density_not_ct3`).
- Theorem `thm-unique-non-iso-2` (L1006–1099): every $CT_3$-space is Fréchet–Urysohn
  (`ct3Space_to_frechetUrysohnSpace`) and in fact strictly Fréchet–Urysohn
  (`ct3Space_to_strictlyFrechetUrysohnSpace`).

## Main declarations

- `Papers.arxiv_2608_13086.ordinal_omega1_weight_eq_density_not_ct3`: for every subspace
  $Y \subseteq \omega_1$, `topologicalWeight Y = topologicalDensity Y`, while
  `¬ CT3Space (Set.Iio (ℵ₁ : Cardinal.{0}).ord)`.
- `Papers.arxiv_2608_13086.ct3Space_to_frechetUrysohnSpace`: every $T_1$ $CT_3$-space is a
  `FrechetUrysohnSpace`.
- `Papers.arxiv_2608_13086.ct3Space_to_strictlyFrechetUrysohnSpace`: Theorem
  `thm-unique-non-iso-2`, every $T_1$ $CT_3$-space is a `StrictlyFrechetUrysohnSpace`.
- `Papers.arxiv_2608_13086.ct3Space_iff_metrizableSpace_of_countable_unique_nonIsolated`:
  Remark following Theorem `metric+one-noniso-be-CT3` (L826–829).

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - Remark following Theorem `metric+one-noniso-be-CT3` (L826–829):
    `ct3Space_iff_metrizableSpace_of_countable_unique_nonIsolated`.
  - Remark following Theorem `CT3-imp-second` (L898):
    `ordinal_omega1_weight_eq_density_not_ct3`.
  - Theorem `thm-unique-non-iso-2` (L1006–1099): `ct3Space_to_frechetUrysohnSpace`,
    `ct3Space_to_strictlyFrechetUrysohnSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Ordinal Set TopologicalSpace Topology
open PaperLib (StrictlyFrechetUrysohnSpace)

/-! ### Remark on $\omega_1$ and the Converse of `CT3-imp-second` (L898) -/

section Omega1WeightDensity

private lemma isOpen_Ioc_ord {γ : Ordinal.{0}} (a b : Set.Iio γ) :
    IsOpen (Set.Ioc a b) := by
  rw [← Set.Ioi_inter_Iic]
  exact isOpen_Ioi.inter (isOpen_Iic_ord b)

private lemma exists_Ioc_subset_of_isOpen_ord {γ : Ordinal.{0}} {U : Set (Set.Iio γ)}
    (hU : IsOpen U) {x : Set.Iio γ} (hxU : x ∈ U) (hx0 : 0 < x.1) :
    ∃ a < x, Set.Ioc a x ⊆ U :=
  (nhdsLE_basis_of_exists_lt ⟨⟨0, hx0.trans x.2⟩, hx0⟩).mem_iff.mp
    (nhdsWithin_le_nhds (hU.mem_nhds hxU))

private lemma card_Iio_ord_eq (c : Cardinal.{0}) :
    #(Set.Iio c.ord) = Cardinal.lift.{1, 0} c := by
  have hmk : Cardinal.lift.{0, 1} #(Set.Iio c.ord) = Cardinal.lift.{1, 0} #(c.ord.ToType) :=
    Cardinal.lift_mk_eq'.mpr ⟨Ordinal.ToType.mk.toEquiv⟩
  simpa only [Cardinal.lift_uzero, Cardinal.mk_toType, Cardinal.card_ord] using hmk

private lemma countable_Iic_of_lt_aleph_one (β : Set.Iio (ℵ₁ : Cardinal.{0}).ord) :
    Countable (Set.Iic β) := by
  have hlt : β.1 + 1 < (ℵ₁ : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).add_one_lt β.2
  have hcard : Ordinal.card (β.1 + 1) ≤ ℵ₀ := by
    rw [← Cardinal.lt_aleph_one_iff]
    exact Cardinal.lt_ord.mp hlt
  have hcnt : Countable (Set.Iio (β.1 + 1)) :=
    Ordinal.ToType.mk.toEquiv.countable_iff.mpr
      (Cardinal.mk_le_aleph0_iff.mp (Cardinal.mk_toType (β.1 + 1) ▸ hcard))
  let f : Set.Iic β → Set.Iio (β.1 + 1) :=
    fun x ↦ ⟨x.1.1, Order.lt_add_one_iff.mpr (show x.1.1 ≤ β.1 from x.2)⟩
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : Set.Iio (β.1 + 1) → Ordinal.{0}) hxy))
  exact hf.countable

private lemma iSup_lt_omega1_of_countable {ι : Type 1} [Countable ι]
    (f : ι → Set.Iio (ℵ₁ : Cardinal.{0}).ord) :
    (⨆ i : ι, (f i).1) < (ℵ₁ : Cardinal.{0}).ord := by
  refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun i ↦ (f i).2
  rw [← Ordinal.lift_cof, Cardinal.isRegular_aleph_one.cof_ord]
  simp

private lemma topologicalWeight_le_density_omega1_subspace
    (Y : Set (Set.Iio (ℵ₁ : Cardinal.{0}).ord)) :
    topologicalWeight Y ≤ topologicalDensity Y := by
  classical
  let w1 : Ordinal.{0} := (ℵ₁ : Cardinal.{0}).ord
  let z0 : Set.Iio w1 := ⟨0, Cardinal.ord_pos.mpr (by simp)⟩
  by_cases hempty : IsEmpty Y
  · rw [topologicalWeight_of_isEmpty, topologicalDensity_of_isEmpty]
  · have : Nonempty Y := not_isEmpty_iff.mp hempty
    by_cases hfin : Y.Finite
    · have : Finite Y := hfin.to_subtype
      have : DiscreteTopology Y := Finite.instDiscreteTopology
      obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity Y
      have hD_univ : D = Set.univ := by
        rw [← (isClosed_discrete D).closure_eq, hD_dense.closure_eq]
      rw [topologicalWeight_eq_card_of_discreteTopology Y, ← hD_card, hD_univ, Cardinal.mk_univ]
    · by_cases hcnt : Y.Countable
      · have : Countable Y := hcnt.to_subtype
        let β0 : Ordinal.{0} := ⨆ y : Y, y.1.1
        have hβ0_lt : β0 < w1 := iSup_lt_omega1_of_countable (fun y : Y ↦ y.1)
        let β : Set.Iio w1 := ⟨β0, hβ0_lt⟩
        have hY_le_β : ∀ y : Y, y.1 ≤ β := fun y ↦
          Subtype.coe_le_coe.mp (Ordinal.le_iSup (fun z : Y ↦ z.1.1) y)
        let preIic0 : Set Y := (Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Iic z0
        let preIoc : Set.Iic β × Set.Iic β → Set Y := fun p ↦
          (Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Ioc p.1.1 p.2.1
        let ℬ : Set (Set Y) := insert preIic0 (Set.range preIoc)
        have hℬ_basis : IsTopologicalBasis ℬ := by
          refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
          · rintro U (rfl | ⟨p, rfl⟩)
            · exact (isOpen_Iic_ord z0).preimage continuous_subtype_val
            · exact (isOpen_Ioc_ord p.1.1 p.2.1).preimage continuous_subtype_val
          · intro y U hyU hU_open
            obtain ⟨U₀, hU₀_open, hU_eq⟩ := isOpen_induced_iff.mp hU_open
            have hyU₀ : y.1 ∈ U₀ := by rwa [← hU_eq] at hyU
            by_cases hy0 : y.1.1 = 0
            · refine ⟨preIic0, Or.inl rfl, ?_, fun z hz ↦ ?_⟩
              · change y.1.1 ≤ 0; rw [hy0]
              · have hzy : z = y := Subtype.ext (Subtype.ext (by
                  have hz0 : z.1.1 ≤ 0 := hz
                  rw [le_zero_iff.mp hz0, hy0]))
                exact hzy ▸ hyU
            · have hy_pos : 0 < y.1.1 := zero_lt_iff.mpr hy0
              obtain ⟨a, hay, ha_sub⟩ := exists_Ioc_subset_of_isOpen_ord hU₀_open hyU₀ hy_pos
              have ha_le : a ≤ β := hay.le.trans (hY_le_β y)
              refine ⟨preIoc (⟨a, ha_le⟩, ⟨y.1, hY_le_β y⟩),
                Or.inr ⟨(⟨a, ha_le⟩, ⟨y.1, hY_le_β y⟩), rfl⟩, ⟨hay, le_rfl⟩, fun z hz ↦ ?_⟩
              rw [← hU_eq]
              exact ha_sub hz
        have : Countable (Set.Iic β) := countable_Iic_of_lt_aleph_one β
        have hℬ_cnt : ℬ.Countable := (Set.countable_range preIoc).insert preIic0
        have hw_le : topologicalWeight Y ≤ ℵ₀ :=
          (topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis).trans
            (Cardinal.mk_le_aleph0_iff.mpr hℬ_cnt)
        obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity Y
        have hD_inf : ¬ D.Finite := fun hD_fin ↦ hfin <| by
          have hD_closed : IsClosed D := hD_fin.isClosed
          have hD_univ : D = Set.univ := by rw [← hD_closed.closure_eq, hD_dense.closure_eq]
          exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp (hD_univ ▸ hD_fin))
        have hd_ge : ℵ₀ ≤ topologicalDensity Y := by
          rw [← hD_card, Cardinal.aleph0_le_mk_iff]
          exact Set.infinite_coe_iff.mpr hD_inf
        exact hw_le.trans hd_ge
      · let ℬ : Set (Set Y) :=
          insert ((Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Iic z0)
            (Set.range fun p : Set.Iio w1 × Set.Iio w1 ↦
              (Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Ioc p.1 p.2)
        have hℬ_basis : IsTopologicalBasis ℬ := by
          refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
          · rintro U (rfl | ⟨p, rfl⟩)
            · exact (isOpen_Iic_ord z0).preimage continuous_subtype_val
            · exact (isOpen_Ioc_ord p.1 p.2).preimage continuous_subtype_val
          · intro y U hyU hU_open
            obtain ⟨U₀, hU₀_open, hU_eq⟩ := isOpen_induced_iff.mp hU_open
            have hyU₀ : y.1 ∈ U₀ := by rwa [← hU_eq] at hyU
            by_cases hy0 : y.1.1 = 0
            · refine ⟨_, Or.inl rfl, ?_, fun z hz ↦ ?_⟩
              · change y.1.1 ≤ 0; rw [hy0]
              · have hzy : z = y := Subtype.ext (Subtype.ext (by
                  have hz0 : z.1.1 ≤ 0 := hz
                  rw [le_zero_iff.mp hz0, hy0]))
                exact hzy ▸ hyU
            · have hy_pos : 0 < y.1.1 := zero_lt_iff.mpr hy0
              obtain ⟨a, hay, ha_sub⟩ := exists_Ioc_subset_of_isOpen_ord hU₀_open hyU₀ hy_pos
              refine ⟨_, Or.inr ⟨(a, y.1), rfl⟩, ⟨hay, le_rfl⟩, fun z hz ↦ ?_⟩
              rw [← hU_eq]
              exact ha_sub hz
        let ω₁L : Cardinal.{1} := Cardinal.lift.{1, 0} ℵ₁
        have hω₁L_inf : (ℵ₀ : Cardinal.{1}) < ω₁L := by
          simp [ω₁L]
        have hw_le : topologicalWeight Y ≤ ω₁L := by
          have h1 : #ℬ ≤ #({((Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Iic z0)} : Set (Set Y)) +
              #(Set.range fun p : Set.Iio w1 × Set.Iio w1 ↦
                (Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Ioc p.1 p.2) := by
            rw [show ℬ = _ ∪ _ from Set.insert_eq _ _]
            exact Cardinal.mk_union_le _ _
          have hcard_w1 : #(Set.Iio w1) = ω₁L := card_Iio_ord_eq ℵ₁
          have hprod : #(Set.Iio w1 × Set.Iio w1) = ω₁L := by
            rw [Cardinal.mk_prod, Cardinal.lift_id, hcard_w1,
              Cardinal.mul_eq_self hω₁L_inf.le]
          have hsum : (1 : Cardinal.{1}) + ω₁L = ω₁L :=
            Cardinal.add_eq_right hω₁L_inf.le (one_le_aleph0.trans hω₁L_inf.le)
          refine (topologicalWeight_le_card_of_isTopologicalBasis hℬ_basis).trans ?_
          refine h1.trans ((add_le_add ?_ (Cardinal.mk_range_le.trans_eq hprod)).trans_eq hsum)
          rw [Cardinal.mk_singleton]
        obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_topologicalDensity Y
        have hD_unc : ¬ Countable D := by
          intro hD_cnt
          let ξ0 : Ordinal.{0} := ⨆ d : D, d.1.1.1
          have hξ0_lt : ξ0 < w1 := iSup_lt_omega1_of_countable (fun d : D ↦ d.1.1)
          let ξ : Set.Iio w1 := ⟨ξ0, hξ0_lt⟩
          let O : Set Y := (Subtype.val : Y → Set.Iio w1) ⁻¹' Set.Ioi ξ
          have hO_open : IsOpen O := isOpen_Ioi.preimage continuous_subtype_val
          have hO_ne : O.Nonempty := by
            by_contra! hO_empty
            have hsub : Y ⊆ (Set.Iic ξ : Set (Set.Iio w1)) := by
              intro x hxY
              have hx_not : ¬ ξ < x := fun h ↦ by
                have hmem : (⟨x, hxY⟩ : Y) ∈ O := h
                rw [hO_empty] at hmem
                exact hmem
              exact not_lt.mp hx_not
            have : Countable (Set.Iic ξ) := countable_Iic_of_lt_aleph_one ξ
            exact hcnt (Set.Countable.mono hsub (Set.countable_coe_iff.mp inferInstance))
          obtain ⟨d, hdO, hdD⟩ := hD_dense.inter_open_nonempty O hO_open hO_ne
          have hd_le : d.1.1 ≤ ξ0 := Ordinal.le_iSup (fun e : D ↦ e.1.1.1) ⟨d, hdD⟩
          exact not_lt_of_ge hd_le hdO
        have hd_ge : ω₁L ≤ topologicalDensity Y := by
          have hlt : (ℵ₀ : Cardinal.{1}) < #D :=
            Cardinal.aleph0_lt_mk_iff.mpr (not_countable_iff.mp hD_unc)
          have hsucc : ω₁L ≤ #D := by
            have heq : ω₁L = Order.succ (ℵ₀ : Cardinal.{1}) := by
              simp [ω₁L, Cardinal.succ_aleph0]
            rw [heq, Order.succ_le_iff]
            exact hlt
          exact hsucc.trans_eq hD_card
        exact hw_le.trans hd_ge

/-- Remark following Theorem `CT3-imp-second` (L898): every subspace $Y$ of $\omega_1$ satisfies
$w(Y) = d(Y)$, yet $\omega_1$ is not $CT_3$, showing that the converse of the first part of
Theorem `CT3-imp-second` fails. -/
theorem ordinal_omega1_weight_eq_density_not_ct3 :
    (∀ Y : Set (Set.Iio (ℵ₁ : Cardinal.{0}).ord),
      topologicalWeight Y = topologicalDensity Y) ∧
      ¬ CT3Space (Set.Iio (ℵ₁ : Cardinal.{0}).ord) := by
  refine ⟨fun Y ↦ le_antisymm (topologicalWeight_le_density_omega1_subspace Y)
    ((topologicalDensity_le_piWeight Y).trans (piWeight_le_topologicalWeight Y)), ?_⟩
  intro hct3
  have hct2 : CT2Space (Set.Iio (ℵ₁ : Cardinal.{0}).ord) := ct3Space_to_ct2Space _
  have hunc : ¬ Countable (Set.Iio (ℵ₁ : Cardinal.{0}).ord) := by
    intro hcnt
    have hle : #(Set.Iio (ℵ₁ : Cardinal.{0}).ord) ≤ (ℵ₀ : Cardinal.{1}) :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [card_Iio_ord_eq] at hle
    simp at hle
  exact not_ct2Space_uncountable_ordinal _ hunc hct2

end Omega1WeightDensity

/-! ### Every $CT_3$-Space is Strictly Fréchet–Urysohn (`thm-unique-non-iso-2`) -/

section StrictFrechetUrysohn

open NonemptyCloseds.VietorisSubspace (splitOpen mem_splitOpen_iff upperOpen mem_upperOpen_iff
  isOpen_upperOpen mem_nhds_iff)

private lemma frechetUrysohnAt_of_ct3Space_compl {X : Type*} [TopologicalSpace X] [T1Space X]
    [hCT3 : CT3Space X] (x₀ : X) {Y : Set X} (hYx₀ : x₀ ∉ Y) (hx₀ : x₀ ∈ closure Y) :
    ∃ u : ℕ → X, (∀ n, u n ∈ Y) ∧ Tendsto u atTop (𝓝 x₀) := by
  classical
  obtain ⟨φ, hφ⟩ := (ct3Space_iff_pointClosed X).mp hCT3
  obtain ⟨hφ_cont, hφ_sep⟩ := isCT3MapPoint_iff.mp hφ
  let 𝒞 : Set (Set X) := {C | C ⊆ Y ∧ C.Nonempty ∧ x₀ ∉ closure C}
  let ℱ : Set (Set X) := {F ∈ 𝒞 | F.Finite}
  have mem_ℱ_of_subset : ∀ {F : Set X}, F ⊆ Y → F.Nonempty → F.Finite → F ∈ ℱ :=
    fun hFY hFne hFfin ↦ ⟨⟨hFY, hFne, fun hxF ↦ by
      rw [hFfin.isClosed.closure_eq] at hxF
      exact hYx₀ (hFY hxF)⟩, hFfin⟩
  have hsplit_for : ∀ C ∈ 𝒞, ∃ F_C ∈ ℱ, F_C ⊆ C ∧
      ∀ (A : VietorisCloseds X) (hAx₀ : x₀ ∉ (A : Set X)),
        F_C ⊆ (A : Set X) → (A : Set X) ⊆ closure C →
          Disjoint ((φ ⟨(x₀, A), mem_pointClosed_iff.mpr hAx₀⟩).2 : Set X) (closure C) := by
    intro C hC
    let clC : VietorisCloseds X :=
      VietorisCloseds.ofNonemptyCloseds ⟨⟨closure C, isClosed_closure⟩, hC.2.1.mono subset_closure⟩
    let qC : pointClosed X := ⟨(x₀, clC), mem_pointClosed_iff.mpr hC.2.2⟩
    have hW₂_mem : (φ qC).2 ∈ upperOpen (closure C)ᶜ := by
      rw [mem_upperOpen_iff, Set.subset_compl_iff_disjoint_left]
      have hdisj := (hφ_sep qC).2.2
      change Disjoint (clC : Set X) ((φ qC).2 : Set X) at hdisj
      rwa [VietorisCloseds.coe_ofNonemptyCloseds] at hdisj
    have hpre_nhds : φ ⁻¹' (Set.univ ×ˢ upperOpen (closure C)ᶜ) ∈ 𝓝 qC :=
      ((isOpen_univ.prod (isOpen_upperOpen isClosed_closure.isOpen_compl)).preimage
        hφ_cont).mem_nhds ⟨Set.mem_univ _, hW₂_mem⟩
    rw [nhds_subtype, Filter.mem_comap, nhds_prod_eq] at hpre_nhds
    obtain ⟨t, ht_nhds, hUG_sub⟩ := hpre_nhds
    rw [Filter.mem_prod_iff] at ht_nhds
    obtain ⟨U₁, hU₁_nhds, G₂, hG₂_nhds, ht_sub⟩ := ht_nhds
    obtain ⟨k, V₀, V, hV₀_open, hV_open, hclC_split, hVG₂⟩ :=
      NonemptyCloseds.VietorisSubspace.mem_nhds_iff.mp hG₂_nhds
    rw [mem_splitOpen_iff] at hclC_split
    have hci : ∀ i : Fin k, ∃ c ∈ C, c ∈ V i := fun i ↦ by
      obtain ⟨z, hzcl, hzV⟩ := hclC_split.2 i
      obtain ⟨c, hcV, hcC⟩ := mem_closure_iff.mp hzcl (V i) (hV_open i) hzV
      exact ⟨c, hcC, hcV⟩
    choose c hcC hcV using hci
    obtain ⟨c₀, hc₀C⟩ := hC.2.1
    let F_C : Set X := insert c₀ (Set.range c)
    have hF_sub : F_C ⊆ C := by
      rintro z (rfl | ⟨i, rfl⟩)
      · exact hc₀C
      · exact hcC i
    have hF_fin : F_C.Finite := (Set.finite_range c).insert c₀
    have hF_ne : F_C.Nonempty := ⟨c₀, Set.mem_insert c₀ _⟩
    refine ⟨F_C, mem_ℱ_of_subset (hF_sub.trans hC.1) hF_ne hF_fin, hF_sub,
      fun A hAx₀ hFA hAcl ↦ ?_⟩
    have hA_split : A ∈ splitOpen V₀ V := by
      rw [mem_splitOpen_iff]
      refine ⟨hAcl.trans hclC_split.1, fun i ↦ ⟨c i, hFA (Set.mem_insert_of_mem c₀ ⟨i, rfl⟩),
        hcV i⟩⟩
    have hqA_mem : ((⟨(x₀, A), mem_pointClosed_iff.mpr hAx₀⟩ : pointClosed X).1 :
        X × VietorisCloseds X) ∈ U₁ ×ˢ G₂ :=
      ⟨mem_of_mem_nhds hU₁_nhds, hVG₂ hA_split⟩
    have hφA := (hUG_sub (ht_sub hqA_mem)).2
    rw [mem_upperOpen_iff, Set.subset_compl_iff_disjoint_left] at hφA
    exact hφA.symm
  let F_pick : 𝒞 → Set X := fun C ↦ (hsplit_for C.1 C.2).choose
  have hF_pick_mem : ∀ C : 𝒞, F_pick C ∈ ℱ := fun C ↦ (hsplit_for C.1 C.2).choose_spec.1
  have hF_pick_sub : ∀ C : 𝒞, F_pick C ⊆ C.1 := fun C ↦ (hsplit_for C.1 C.2).choose_spec.2.1
  have hF_pick_sep : ∀ (C : 𝒞) (A : VietorisCloseds X) (hAx₀ : x₀ ∉ (A : Set X)),
      F_pick C ⊆ (A : Set X) → (A : Set X) ⊆ closure C.1 →
        Disjoint ((φ ⟨(x₀, A), mem_pointClosed_iff.mpr hAx₀⟩).2 : Set X) (closure C.1) :=
    fun C ↦ (hsplit_for C.1 C.2).choose_spec.2.2
  let 𝒞_sub : Set X → Set (Set X) := fun F ↦ {C | ∃ hC : C ∈ 𝒞, F_pick ⟨C, hC⟩ ⊆ F}
  have hClaim1 : ∀ F₀ ∈ ℱ, ¬ (∀ A ∈ ℱ, ∃ C ∈ 𝒞_sub F₀, A ⊆ C) := by
    intro F₀ hF₀ hcov
    let clF₀ : VietorisCloseds X :=
      VietorisCloseds.ofNonemptyCloseds ⟨⟨F₀, hF₀.2.isClosed⟩, hF₀.1.2.1⟩
    have hF₀x₀ : x₀ ∉ (clF₀ : Set X) := fun hx ↦ hYx₀ (hF₀.1.1 hx)
    let qF₀ : pointClosed X := ⟨(x₀, clF₀), mem_pointClosed_iff.mpr hF₀x₀⟩
    have hY_disj : Disjoint Y ((φ qF₀).2 : Set X) := by
      rw [Set.disjoint_left]
      intro y hyY hyφ2
      have hAy : insert y F₀ ∈ ℱ :=
        mem_ℱ_of_subset (Set.insert_subset hyY hF₀.1.1) ⟨y, Set.mem_insert y F₀⟩ (hF₀.2.insert y)
      obtain ⟨C, ⟨hC_𝒞, hFC_sub⟩, hAC⟩ := hcov (insert y F₀) hAy
      have hdisj := hF_pick_sep ⟨C, hC_𝒞⟩ clF₀ hF₀x₀ hFC_sub
        ((Set.subset_insert y F₀ |>.trans hAC).trans subset_closure)
      exact Set.disjoint_right.mp hdisj (subset_closure (hAC (Set.mem_insert y F₀))) hyφ2
    have hY_sub1 : Y ⊆ ((φ qF₀).1 : Set X) := fun y hyY ↦ by
      have hmem : y ∈ ((φ qF₀).1 : Set X) ∪ (φ qF₀).2 := (hφ_sep qF₀).1 ▸ Set.mem_univ y
      exact hmem.resolve_right (Set.disjoint_left.mp hY_disj hyY)
    have hx₀_in1 : x₀ ∈ ((φ qF₀).1 : Set X) :=
      (closure_minimal hY_sub1 (φ qF₀).1.isClosed) hx₀
    exact (hφ_sep qF₀).2.1 hx₀_in1
  let 𝒟_sub : Set X → Set (Set X) := fun F ↦ {D ∈ 𝒞 | ∀ C ∈ 𝒞_sub F, ¬ (D ⊆ C)}
  have hClaim2_1 : ∀ F : Set X, Disjoint (𝒞_sub F) (𝒟_sub F) := fun F ↦
    Set.disjoint_left.mpr fun D hD1 hD2 ↦ hD2.2 D hD1 Subset.rfl
  have hClaim2_2 : ∀ F ∈ ℱ, (𝒟_sub F ∩ ℱ).Nonempty := fun F hF ↦ by
    have hnot := hClaim1 F hF
    push Not at hnot
    obtain ⟨A, hAℱ, hA𝒟⟩ := hnot
    exact ⟨A, ⟨hAℱ.1, hA𝒟⟩, hAℱ⟩
  have hClaim2_3 : ∀ {F F' : Set X}, F ⊆ F' → 𝒟_sub F' ⊆ 𝒟_sub F :=
    fun hFF' D hD ↦ ⟨hD.1, fun C ⟨hC, hFC⟩ ↦ hD.2 C ⟨hC, hFC.trans hFF'⟩⟩
  have hClaim2_4 : ∀ {F D D' : Set X}, D ∈ 𝒟_sub F → D' ∈ 𝒞 → D ⊆ D' → D' ∈ 𝒟_sub F :=
    fun hD hD' hDD' ↦ ⟨hD', fun C hC hD'C ↦ hD.2 C hC (hDD'.trans hD'C)⟩
  let 𝒟 : Set (Set X) := {D ∈ 𝒞 | ∀ F ∈ ℱ, F ⊆ D → D ∈ 𝒟_sub F}
  have hClaim3 : 𝒟 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro D ⟨hD_𝒞, hD_all⟩
    have hFD_in : D ∈ 𝒟_sub (F_pick ⟨D, hD_𝒞⟩) :=
      hD_all (F_pick ⟨D, hD_𝒞⟩) (hF_pick_mem ⟨D, hD_𝒞⟩) (hF_pick_sub ⟨D, hD_𝒞⟩)
    have hCD_in : D ∈ 𝒞_sub (F_pick ⟨D, hD_𝒞⟩) := ⟨hD_𝒞, Subset.rfl⟩
    exact Set.disjoint_left.mp (hClaim2_1 (F_pick ⟨D, hD_𝒞⟩)) hCD_in hFD_in
  have hY_ne : Y.Nonempty := by
    by_contra! hY_empty
    rw [hY_empty, closure_empty] at hx₀
    exact hx₀
  let y₀ : X := hY_ne.choose
  let F₀_set : Set X := {y₀}
  have hF₀_ℱ : F₀_set ∈ ℱ :=
    mem_ℱ_of_subset (Set.singleton_subset_iff.mpr hY_ne.choose_spec) ⟨y₀, rfl⟩
      (Set.finite_singleton y₀)
  let nextF : {F : Set X // F ∈ ℱ} → {F : Set X // F ∈ ℱ} := fun F ↦
    let E := (hClaim2_2 F.1 F.2).choose
    let hE := (hClaim2_2 F.1 F.2).choose_spec
    ⟨F.1 ∪ E, mem_ℱ_of_subset (Set.union_subset F.2.1.1 hE.2.1.1)
      (F.2.1.2.1.mono Set.subset_union_left) (F.2.2.union hE.2.2)⟩
  let F_seq : ℕ → {F : Set X // F ∈ ℱ} := Nat.rec ⟨F₀_set, hF₀_ℱ⟩ (fun _ F ↦ nextF F)
  have hF_mono : ∀ {m n : ℕ}, m ≤ n → (F_seq m).1 ⊆ (F_seq n).1 := by
    intro m n hmn
    induction n with
    | zero => rw [Nat.le_zero.mp hmn]
    | succ k ih =>
      rcases Nat.le_succ_iff.mp hmn with hmk | rfl
      · exact (ih hmk).trans Set.subset_union_left
      · exact Subset.rfl
  have hF_step : ∀ n : ℕ, (F_seq (n + 1)).1 ∈ 𝒟_sub (F_seq n).1 := fun n ↦ by
    have hE := (hClaim2_2 (F_seq n).1 (F_seq n).2).choose_spec
    exact hClaim2_4 hE.1 (F_seq (n + 1)).2.1 Set.subset_union_right
  let A : Set X := ⋃ n : ℕ, (F_seq n).1
  have hA_sub : A ⊆ Y := Set.iUnion_subset fun n ↦ (F_seq n).2.1.1
  have hA_ne : A.Nonempty := (F_seq 0).2.1.2.1.mono (Set.subset_iUnion (fun n ↦ (F_seq n).1) 0)
  have hA_cnt : A.Countable := Set.countable_iUnion fun n ↦ (F_seq n).2.2.countable
  have hx₀_clA : x₀ ∈ closure A := by
    by_contra hx₀_not_clA
    have hA_𝒞 : A ∈ 𝒞 := ⟨hA_sub, hA_ne, hx₀_not_clA⟩
    have hA_𝒟 : A ∈ 𝒟 := by
      refine ⟨hA_𝒞, fun F hF_ℱ hFA ↦ ?_⟩
      let idx : X → ℕ := fun x ↦ if hx : x ∈ A then (Set.mem_iUnion.mp hx).choose else 0
      let N : ℕ := hF_ℱ.2.toFinset.sup idx
      have hF_sub_N : F ⊆ (F_seq N).1 := fun x hxF ↦ by
        have hxA : x ∈ A := hFA hxF
        have hidx : idx x ≤ N :=
          Finset.le_sup (f := idx) (hF_ℱ.2.mem_toFinset.mpr hxF)
        have hx_idx : x ∈ (F_seq (idx x)).1 := by
          simp only [idx, hxA, ↓reduceDIte]
          exact (Set.mem_iUnion.mp hxA).choose_spec
        exact hF_mono hidx hx_idx
      have h_next : (F_seq (N + 1)).1 ∈ 𝒟_sub F := (hClaim2_3 hF_sub_N) (hF_step N)
      exact hClaim2_4 h_next hA_𝒞 (Set.subset_iUnion (fun n ↦ (F_seq n).1) (N + 1))
    rw [hClaim3] at hA_𝒟
    exact hA_𝒟
  let S : Set X := insert x₀ A
  have hS_cnt : Countable S := (hA_cnt.insert x₀).to_subtype
  have : SeparableSpace S := inferInstance
  have : MetrizableSpace S := metrizableSpace_subspace_of_ct3_separable X
  let x₀S : S := ⟨x₀, Set.mem_insert x₀ A⟩
  let A' : Set S := (Subtype.val : S → X) ⁻¹' A
  have hx₀S_cl : x₀S ∈ closure A' := by
    rw [mem_closure_iff]
    intro U' hU'_open hx₀U'
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hU'_open
    have hx₀U : x₀ ∈ U := by rwa [← hU_eq] at hx₀U'
    obtain ⟨a, haU, haA⟩ := mem_closure_iff.mp hx₀_clA U hU_open hx₀U
    exact ⟨⟨a, Set.mem_insert_of_mem x₀ haA⟩, by rwa [← hU_eq], haA⟩
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    PaperLib.frechetUrysohnAt_iff.mp
      (PaperLib.FrechetUrysohnSpace.frechetUrysohnAt x₀S) A' hx₀S_cl
  exact ⟨fun n ↦ (v n).1, fun n ↦ hA_sub (hv_mem n),
    continuous_subtype_val.continuousAt.tendsto.comp hv_lim⟩

/-- Every $CT_3$-space is a `FrechetUrysohnSpace`. -/
theorem ct3Space_to_frechetUrysohnSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [CT3Space X] : FrechetUrysohnSpace X := by
  refine PaperLib.frechetUrysohnSpace_iff_forall_frechetUrysohnAt.mpr fun x₀ ↦ ?_
  refine PaperLib.frechetUrysohnAt_iff.mpr fun A hx₀ ↦ ?_
  by_cases hx₀A : x₀ ∈ A
  · exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀A, tendsto_const_nhds⟩
  · exact frechetUrysohnAt_of_ct3Space_compl x₀ hx₀A hx₀

/-- Theorem `thm-unique-non-iso-2`: every $CT_3$-space is a `StrictlyFrechetUrysohnSpace`. -/
theorem ct3Space_to_strictlyFrechetUrysohnSpace (X : Type*) [TopologicalSpace X] [T1Space X]
    [CT3Space X] : StrictlyFrechetUrysohnSpace X := by
  classical
  have _ : FrechetUrysohnSpace X := ct3Space_to_frechetUrysohnSpace X
  refine PaperLib.strictlyFrechetUrysohnSpace_iff.mpr fun x₀ A hx₀ ↦ ?_
  have hseq : ∀ n : ℕ, ∃ u : ℕ → X, (∀ k, u k ∈ A n) ∧ Tendsto u atTop (𝓝 x₀) :=
    fun n ↦ PaperLib.frechetUrysohnAt_iff.mp
      (PaperLib.FrechetUrysohnSpace.frechetUrysohnAt x₀) (A n) (hx₀ n)
  choose s hs_mem hs_lim using hseq
  let C : ℕ → Set X := fun n ↦ Set.range (s n)
  let S : Set X := insert x₀ (⋃ n : ℕ, C n)
  have hS_cnt : Countable S :=
    ((Set.countable_iUnion fun n ↦ Set.countable_range (s n)).insert x₀).to_subtype
  have : SeparableSpace S := inferInstance
  have : MetrizableSpace S := metrizableSpace_subspace_of_ct3_separable X
  let x₀S : S := ⟨x₀, Set.mem_insert x₀ _⟩
  let B : ℕ → Set S := fun n ↦ (Subtype.val : S → X) ⁻¹' C n
  have hx₀S_cl : ∀ n : ℕ, x₀S ∈ closure (B n) := fun n ↦ by
    let uS : ℕ → S := fun k ↦
      ⟨s n k, Set.mem_insert_of_mem x₀ (Set.mem_iUnion.mpr ⟨n, ⟨k, rfl⟩⟩)⟩
    have huS_mem : ∀ k, uS k ∈ B n := fun k ↦ ⟨k, rfl⟩
    have huS_lim : Tendsto uS atTop (𝓝 x₀S) := tendsto_subtype_rng.mpr (hs_lim n)
    exact mem_closure_of_tendsto huS_lim (Filter.Eventually.of_forall huS_mem)
  obtain ⟨v, hv_mem, hv_lim⟩ :=
    (PaperLib.strictlyFrechetUrysohnSpace_iff.mp inferInstance x₀S) B hx₀S_cl
  refine ⟨fun n ↦ (v n).1, fun n ↦ ?_, continuous_subtype_val.continuousAt.tendsto.comp hv_lim⟩
  obtain ⟨k, hk⟩ := hv_mem n
  change (v n).1 ∈ A n
  rw [← hk]
  exact hs_mem n k

end StrictFrechetUrysohn

/-! ### Remark Following `metric+one-noniso-be-CT3` (L826–829) -/

section CountableUniqueNonIsolated

/-- Remark following Theorem `metric+one-noniso-be-CT3`
(`Axioms-of-contiuous-separation_2.tex:826-829`): for a countable $T_1$-space $X$ with a unique
non-isolated point $x_0$, $X$ is $CT_3$ if and only if $X$ is metrizable. -/
theorem ct3Space_iff_metrizableSpace_of_countable_unique_nonIsolated {X : Type*}
    [TopologicalSpace X] [T1Space X] [Countable X] (x₀ : X)
    (hx₀ : ¬ IsOpen ({x₀} : Set X)) (hiso : ∀ y : X, y ≠ x₀ → IsOpen ({y} : Set X)) :
    CT3Space X ↔ MetrizableSpace X := by
  constructor
  · intro _
    have : SeparableSpace (Set.univ : Set X) := inferInstance
    have : MetrizableSpace (Set.univ : Set X) := metrizableSpace_subspace_of_ct3_separable X
    exact (Homeomorph.Set.univ X).symm.isEmbedding.metrizableSpace
  · intro _
    let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    exact @ct3Space_of_metric_unique_nonIsolated X m x₀ hx₀ hiso

end CountableUniqueNonIsolated

end Papers.arxiv_2608_13086
