module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.IncidenceChoosability.Basic

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Papers.arxiv_2610_09565.IncidenceChoosability.Reductions
import TauCeti.Combinatorics.Graph.Incidence.Basic

/-!
# Multigraph Incidence Choosability and Kang--Park's Theorem

This module re-exports the multigraph incidence choosability API from
`Papers.arxiv_2610_09565.IncidenceChoosability.Basic` and gives a complete, self-contained
constructive proof under standard Lean axioms of Kang and Park's theorem
(`isIncidenceChoosable_six_of_loopless_subcubic`): every loopless finite-edge subcubic multigraph
is incidence `6`-choosable, and hence has `incidenceChoiceNumber H ≤ 6` and admits a proper
`6`-coloring of its incidences. Tightness is witnessed by the `3`-edge banana multigraph `Θ₃`,
whose incidence graph is `K₆` and whose incidence choice number equals `6`.

## Main declarations

* `Papers.arxiv_2610_09565.Incidence`, `Papers.arxiv_2610_09565.IncidenceAdj`,
  `Papers.arxiv_2610_09565.incidenceGraph`: re-exported from
  `IncidenceChoosability.Basic`.
* `Papers.arxiv_2610_09565.IsIncidenceListColoring`,
  `Papers.arxiv_2610_09565.IsIncidenceChoosable`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumberENat`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumber`: re-exported incidence list coloring and
  choice-number definitions and API.
* `Papers.arxiv_2610_09565.isIncidenceChoosable_six_of_loopless_subcubic`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumberENat_le_six_of_loopless_subcubic`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumber_le_six_of_loopless_subcubic`,
  `Papers.arxiv_2610_09565.exists_incidenceColoring_fin_six`: Kang--Park's theorem and its
  choice-number and `Fin 6` coloring corollaries.
* `Papers.arxiv_2610_09565.isIncidenceChoosable_six_complete_fin_four`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumberENat_banana_fin_three`,
  `Papers.arxiv_2610_09565.incidenceChoiceNumber_banana_fin_three`: non-vacuity and tightness
  benchmarks on `K₄` and `Θ₃`.

## Source correspondence

Source file: `sections/cubic.tex` (lines 186--218):

* Lines 186--190: `Incidence`, `IncidenceAdj`, `incidenceGraph`.
* Lines 190--210: `IsIncidenceListColoring`, `IsIncidenceChoosable`,
  `incidenceChoiceNumberENat`, `incidenceChoiceNumber`.
* `\label{thm:kang-park}` (Theorem 4, citing Kang and Park 2019):
  `isIncidenceChoosable_six_of_loopless_subcubic`,
  `incidenceChoiceNumberENat_le_six_of_loopless_subcubic`,
  `incidenceChoiceNumber_le_six_of_loopless_subcubic`, `exists_incidenceColoring_fin_six`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09565

open Set
open scoped Graph

/-! ### Private Simple Cubic Reduction and Edge-Count Induction -/

section KangParkProof

open Internal

private lemma incidence_simple_cubic_case {α β : Type*} (H : Graph α β) [H.Loopless] [Finite E(H)]
    (hE_ne : E(H).Nonempty)
    (hdeg3 : ∀ w ∈ V(H), H.degree w = 0 ∨ H.degree w = 3)
    (hsimple : ∀ x y, H.edgeMultiplicity x y ≤ 1)
    (hIH : ∀ F : Set β, (E(H) ∩ F).Nonempty → IsIncidenceChoosable (H.deleteEdges F) 6) :
    IsIncidenceChoosable H 6 := by
  classical
  cases nonempty_fintype (Incidence H)
  let baseSG : SimpleGraph α :=
    { Adj := H.Adj
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ H.not_adj_self x h⟩ }
  obtain ⟨eInit, heInit⟩ := hE_ne
  obtain ⟨a₀, b₀, hab₀⟩ := H.exists_isLink_of_mem_edgeSet heInit
  let CV : Set α := {w | baseSG.Reachable a₀ w}
  let CE : Set β := {e ∈ E(H) | ∃ w ∈ CV, H.Inc e w}
  have ha₀_CV : a₀ ∈ CV := SimpleGraph.Reachable.refl a₀
  have heInit_CE : eInit ∈ CE := ⟨heInit, a₀, ha₀_CV, hab₀.inc_left⟩
  have hCE_sub : CE ⊆ E(H) := fun _ h ↦ h.1
  by_cases hCE_eq : CE = E(H)
  · have hinc_CV : ∀ p : Incidence H, p.vertex ∈ CV := fun p ↦ by
      obtain ⟨_, w, hw, hinc⟩ := (hCE_eq ▸ p.edge_mem : p.edge ∈ CE)
      obtain ⟨z, hz⟩ := p.inc
      rcases hinc.eq_or_eq_of_isLink hz with rfl | rfl
      · exact hw
      · exact hw.trans (SimpleGraph.Adj.reachable hz.symm.adj)
    have hCV_deg : ∀ w ∈ CV, H.degree w = 3 := fun w hw ↦ by
      have hw_pos : 0 < H.degree w ∧ w ∈ V(H) := by
        by_cases hwa : w = a₀
        · rw [hwa, H.degree_eq_incidenceCount, Graph.incidenceCount_def,
            Set.ncard_pos (H.finite_incidenceSet a₀)]
          exact ⟨⟨eInit, hab₀.inc_left⟩, hab₀.left_mem⟩
        · obtain ⟨p⟩ := hw
          obtain ⟨e, he⟩ := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hwa))
          rw [H.degree_eq_incidenceCount, Graph.incidenceCount_def,
            Set.ncard_pos (H.finite_incidenceSet w)]
          exact ⟨⟨e, he.inc_right⟩, he.right_mem⟩
      exact (hdeg3 w hw_pos.2).resolve_left (by omega)
    have hCV_fin : CV.Finite := (Set.finite_range (Incidence.vertex : Incidence H → α)).subset
      fun w hw ↦ by
        have hpos : 0 < (H.incidenceSet w).ncard := by
          rw [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount, hCV_deg w hw]; omega
        obtain ⟨e, he⟩ := (Set.ncard_pos (H.finite_incidenceSet w)).mp hpos
        exact ⟨⟨w, e, he⟩, rfl⟩
    have := hCV_fin.fintype
    let S : SimpleGraph CV := baseSG.induce CV
    have hS_conn : S.Connected := by
      have hr : ∀ w : CV, S.Reachable ⟨a₀, ha₀_CV⟩ w := fun w ↦ by
        obtain ⟨p⟩ := w.2; exact ⟨p.induce CV fun z hz ↦ ⟨p.takeUntil z hz⟩⟩
      have : Nonempty CV := ⟨⟨a₀, ha₀_CV⟩⟩
      exact ⟨fun a b ↦ (hr a).symm.trans (hr b)⟩
    have hS_reg : S.IsRegularOfDegree 3 := fun w ↦ by
      have hdw : (H.incidenceSet w.1).ncard = 3 := by
        rw [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount]; exact hCV_deg w.1 w.2
      have hbij : (S.neighborSet w).ncard = (H.incidenceSet w.1).ncard := by
        refine Set.ncard_congr (fun z hz ↦ (hz : baseSG.Adj w.1 z.1).choose)
          (fun z hz ↦ (hz : baseSG.Adj w.1 z.1).choose_spec.inc_left) ?_ ?_
        · intro z₁ z₂ hz₁ hz₂ heq
          exact Subtype.ext ((hz₁ : baseSG.Adj w.1 z₁.1).choose_spec.right_unique
            (heq ▸ (hz₂ : baseSG.Adj w.1 z₂.1).choose_spec))
        · intro e he
          obtain ⟨z, hz⟩ := (he : H.Inc e w.1)
          have hzCV : z ∈ CV := w.2.trans (SimpleGraph.Adj.reachable hz.adj)
          have hz_adj : S.Adj w ⟨z, hzCV⟩ := hz.adj
          refine ⟨⟨z, hzCV⟩, hz_adj, ?_⟩
          have hl' := hz_adj.choose_spec
          have hcard := hsimple w.1 z; rw [Graph.edgeMultiplicity_def] at hcard
          by_contra hne
          have h2 : 2 ≤ (H.linkEdgeSet w.1 z).ncard := by
            rw [← Set.ncard_pair (Ne.symm hne)]
            refine Set.ncard_le_ncard (fun f hf ↦ ?_) ((H.finite_incidenceSet w.1).subset
              (Graph.linkEdgeSet_subset_incidenceSet_left _ _ _))
            rw [Graph.mem_linkEdgeSet_iff]
            rcases hf with rfl | rfl; exacts [hz, hl']
          omega
      rw [SimpleGraph.ncard_neighborSet, hdw] at hbij
      exact hbij
    obtain ⟨u₀, v₀, huv_S, hS_del_conn⟩ := exists_adj_connected_induce_compl_pair hS_conn hS_reg
    obtain ⟨e₀, he₀⟩ := (huv_S : H.Adj u₀.1 v₀.1)
    have huv_ne : u₀.1 ≠ v₀.1 := he₀.ne
    have hdu₀ : H.degree u₀.1 = 3 := hCV_deg u₀.1 u₀.2
    have hdv₀ : H.degree v₀.1 = 3 := hCV_deg v₀.1 v₀.2
    have huniq_edge : ∀ ⦃a b : β⦄, ∀ ⦃w z : α⦄, H.IsLink a w z → H.IsLink b w z → a = b := by
      intro a b w z ha hb; by_contra hab
      have hcard := hsimple w z; rw [Graph.edgeMultiplicity_def] at hcard
      have h2 : 2 ≤ (H.linkEdgeSet w z).ncard := by
        rw [← Set.ncard_pair hab]
        refine Set.ncard_le_ncard (fun f hf ↦ ?_)
          ((H.finite_incidenceSet w).subset (Graph.linkEdgeSet_subset_incidenceSet_left _ _ _))
        rw [Graph.mem_linkEdgeSet_iff]
        rcases hf with rfl | rfl; exacts [ha, hb]
      omega
    have hinc_u_sub : {e₀} ⊂ H.incidenceSet u₀.1 := ssubset_iff_subset_ne.mpr
      ⟨Set.singleton_subset_iff.mpr he₀.inc_left, fun h ↦ by
        have : (H.incidenceSet u₀.1).ncard = 1 := by rw [← h, Set.ncard_singleton]
        rw [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount] at this; omega⟩
    obtain ⟨f₁, hf₁_in, hf₁_ne⟩ := Set.exists_of_ssubset hinc_u_sub
    rw [Set.mem_singleton_iff, ← ne_eq] at hf₁_ne
    obtain ⟨f₂, hf₂_not, hinc_u⟩ :=
      incidenceSet_eq_triple_of_pair H hdu₀ hf₁_ne.symm he₀.inc_left hf₁_in
    have hf₂_ne0 : f₂ ≠ e₀ := fun h ↦ hf₂_not (h ▸ Set.mem_insert _ _)
    have hf₂_ne1 : f₂ ≠ f₁ := fun h ↦ hf₂_not (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hinc_v_sub : {e₀} ⊂ H.incidenceSet v₀.1 := ssubset_iff_subset_ne.mpr
      ⟨Set.singleton_subset_iff.mpr he₀.inc_right, fun h ↦ by
        have : (H.incidenceSet v₀.1).ncard = 1 := by rw [← h, Set.ncard_singleton]
        rw [← Graph.incidenceCount_def, ← H.degree_eq_incidenceCount] at this; omega⟩
    obtain ⟨g₁', hg₁'_in, hg₁'_ne⟩ := Set.exists_of_ssubset hinc_v_sub
    rw [Set.mem_singleton_iff, ← ne_eq] at hg₁'_ne
    obtain ⟨g₂', hg₂'_not, hinc_v'⟩ :=
      incidenceSet_eq_triple_of_pair H hdv₀ hg₁'_ne.symm he₀.inc_right hg₁'_in
    have hf₁_inc : H.Inc f₁ u₀.1 := hf₁_in
    have hf₂_inc : H.Inc f₂ u₀.1 := by
      rw [← Graph.mem_incidenceSet, hinc_u]; exact Set.mem_insert _ _
    let x₁ := hf₁_inc.other; let x₂ := hf₂_inc.other
    have hux1 : H.IsLink f₁ u₀.1 x₁ := hf₁_inc.isLink_other
    have hux2 : H.IsLink f₂ u₀.1 x₂ := hf₂_inc.isLink_other
    have hx1_u : x₁ ≠ u₀.1 := hux1.ne.symm; have hx2_u : x₂ ≠ u₀.1 := hux2.ne.symm
    have hx1_v : x₁ ≠ v₀.1 := fun h ↦ hf₁_ne (huniq_edge hux1 (h ▸ he₀))
    have hx2_v : x₂ ≠ v₀.1 := fun h ↦ hf₂_ne0 (huniq_edge hux2 (h ▸ he₀))
    have hx12 : x₁ ≠ x₂ := fun h ↦ hf₂_ne1 (huniq_edge hux2 (h ▸ hux1))
    have hg₁'_inc : H.Inc g₁' v₀.1 := hg₁'_in
    have hg₂'_inc : H.Inc g₂' v₀.1 := by
      rw [← Graph.mem_incidenceSet, hinc_v']; exact Set.mem_insert _ _
    have hg'_ne12 : g₂' ≠ g₁' := fun h ↦
      hg₂'_not (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hg'_ne20 : g₂' ≠ e₀ := fun h ↦ hg₂'_not (h ▸ Set.mem_insert _ _)
    have hy'_ne : hg₁'_inc.other ≠ hg₂'_inc.other := fun h ↦
      hg'_ne12 (huniq_edge hg₂'_inc.isLink_other (h ▸ hg₁'_inc.isLink_other))
    have hchoose_g : ∃ g₁ g₂ : β, ∃ y₁ y₂ : α,
        g₁ ≠ e₀ ∧ g₂ ≠ e₀ ∧ g₁ ≠ g₂ ∧ H.incidenceSet v₀.1 = {g₂, g₁, e₀} ∧
        H.IsLink g₁ v₀.1 y₁ ∧ H.IsLink g₂ v₀.1 y₂ ∧ y₂ ≠ x₁ := by
      by_cases hy2x1 : hg₂'_inc.other = x₁
      · refine ⟨g₂', g₁', hg₂'_inc.other, hg₁'_inc.other, hg'_ne20, hg₁'_ne, hg'_ne12,
          ?_, hg₂'_inc.isLink_other, hg₁'_inc.isLink_other, fun h ↦ hy'_ne (h.trans hy2x1.symm)⟩
        rw [hinc_v']; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      · refine ⟨g₁', g₂', hg₁'_inc.other, hg₂'_inc.other, hg₁'_ne, hg'_ne20, hg'_ne12.symm,
          ?_, hg₁'_inc.isLink_other, hg₂'_inc.isLink_other, hy2x1⟩
        rw [hinc_v']; ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨g₁, g₂, y₁, y₂, hg1_0, hg2_0, hg12, hinc_v, hvy1, hvy2, hy2_x1⟩ := hchoose_g
    have hy1_u : y₁ ≠ u₀.1 := fun h ↦ hg1_0 (huniq_edge hvy1 (h ▸ he₀.symm))
    have hy2_u : y₂ ≠ u₀.1 := fun h ↦ hg2_0 (huniq_edge hvy2 (h ▸ he₀.symm))
    have hfg11 : f₁ ≠ g₁ := fun h ↦ by
      rcases hux1.left_eq_or_eq (h ▸ hvy1) with hu | hu; exacts [huv_ne hu, hy1_u hu.symm]
    have hfg12 : f₁ ≠ g₂ := fun h ↦ by
      rcases hux1.left_eq_or_eq (h ▸ hvy2) with hu | hu; exacts [huv_ne hu, hy2_u hu.symm]
    let p₁ : Incidence H := ⟨u₀.1, f₁, hux1.inc_left⟩
    let q₁ : Incidence H := ⟨x₁, f₁, hux1.inc_right⟩
    let p₂ : Incidence H := ⟨v₀.1, g₁, hvy1.inc_left⟩
    let q₂ : Incidence H := ⟨v₀.1, g₂, hvy2.inc_left⟩
    let ru : Incidence H := ⟨u₀.1, e₀, he₀.inc_left⟩
    let rv : Incidence H := ⟨v₀.1, e₀, he₀.inc_right⟩
    let pf2 : Incidence H := ⟨u₀.1, f₂, hux2.inc_left⟩
    let qx2 : Incidence H := ⟨x₂, f₂, hux2.inc_right⟩
    let P₀ : Finset (Incidence H) := {p₁, q₁, p₂, q₂}
    let Q : Finset (Incidence H) := Finset.univ \ P₀
    let R₀ : Finset (Incidence H) := {ru, rv}
    have hp1_q1 : p₁ ≠ q₁ := fun h ↦ hx1_u (congrArg Incidence.vertex h).symm
    have hp1_p2 : p₁ ≠ p₂ := fun h ↦ huv_ne (congrArg Incidence.vertex h)
    have hp1_q2 : p₁ ≠ q₂ := fun h ↦ huv_ne (congrArg Incidence.vertex h)
    have hq1_p2 : q₁ ≠ p₂ := fun h ↦ hx1_v (congrArg Incidence.vertex h)
    have hq1_q2 : q₁ ≠ q₂ := fun h ↦ hx1_v (congrArg Incidence.vertex h)
    have hp2_q2 : p₂ ≠ q₂ := fun h ↦ hg12 (congrArg Incidence.edge h)
    have hru_rv : ru ≠ rv := fun h ↦ huv_ne (congrArg Incidence.vertex h)
    have hR₀_sub_Q : R₀ ⊆ Q := fun r hr ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [P₀, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rintro (h | h | h | h)
        exacts [hf₁_ne.symm (congrArg Incidence.edge h), hx1_u (congrArg Incidence.vertex h).symm,
          huv_ne (congrArg Incidence.vertex h), huv_ne (congrArg Incidence.vertex h)]
      · rw [Finset.mem_singleton.mp hr]
        rintro (h | h | h | h)
        exacts [huv_ne.symm (congrArg Incidence.vertex h), hx1_v.symm (congrArg Incidence.vertex h),
          hg1_0.symm (congrArg Incidence.edge h), hg2_0.symm (congrArg Incidence.edge h)]⟩
    have hnot_p1_p2 : ¬ (incidenceGraph H).Adj p₁ p₂ := fun hadj ↦ by
      rcases hadj.2 with hv | he | hl1 | hl2
      exacts [huv_ne hv, hfg11 he, hx1_v (hux1.right_unique hl1),
        hy1_u (hvy1.right_unique hl2.symm)]
    have hnot_p1_q2 : ¬ (incidenceGraph H).Adj p₁ q₂ := fun hadj ↦ by
      rcases hadj.2 with hv | he | hl1 | hl2
      exacts [huv_ne hv, hfg12 he, hx1_v (hux1.right_unique hl1),
        hy2_u (hvy2.right_unique hl2.symm)]
    have hnot_q1_q2 : ¬ (incidenceGraph H).Adj q₁ q₂ := fun hadj ↦ by
      rcases hadj.2 with hv | he | hl1 | hl2
      exacts [hx1_v hv, hfg12 he, huv_ne (hux1.symm.right_unique hl1),
        hy2_x1 (hvy2.right_unique hl2.symm)]
    have hdeg_all : ∀ z : Incidence H, (incidenceGraph H).degree z ≤ 7 := fun z ↦ by
      have hle := degree_incidenceGraph_le z
      have hdz : H.degree z.vertex = 3 := hCV_deg z.vertex (hinc_CV z)
      have hdo : H.degree z.other = 3 := hCV_deg z.other
        ((hinc_CV z).trans (SimpleGraph.Adj.reachable z.isLink_other.adj))
      have hm : 1 ≤ H.edgeMultiplicity z.vertex z.other := by
        have hpos : 0 < (H.linkEdgeSet z.vertex z.other).ncard :=
          (Set.ncard_pos ((H.finite_incidenceSet z.vertex).subset
            (Graph.linkEdgeSet_subset_incidenceSet_left H z.vertex z.other))).mpr
            ⟨z.edge, (Graph.mem_linkEdgeSet_iff H z.vertex z.other z.edge).mpr z.isLink_other⟩
        rw [Graph.edgeMultiplicity_def]; omega
      rw [hdz, hdo] at hle; omega
    intro L hL
    obtain ⟨c1, hc1, c2, hc2, c3, hc3, c4, hc4, hc12, hc23, hc34, hUu_save, hUv_save⟩ :=
      color_p4_saving (L ru) (L rv) (L p₁) (L q₁) (L p₂) (L q₂)
        (hL ru) (hL rv) (hL p₁) (hL q₁) (hL p₂) (hL q₂)
    let φ₀ : Incidence H → ℕ := fun r ↦
      if r = p₁ then c1 else if r = q₁ then c2 else if r = p₂ then c3
      else if r = q₂ then c4 else 0
    have hφ₀_p1 : φ₀ p₁ = c1 := by simp [φ₀]
    have hφ₀_q1 : φ₀ q₁ = c2 := by simp [φ₀, hp1_q1.symm]
    have hφ₀_p2 : φ₀ p₂ = c3 := by simp [φ₀, hp1_p2.symm, hq1_p2.symm]
    have hφ₀_q2 : φ₀ q₂ = c4 := by simp [φ₀, hp1_q2.symm, hq1_q2.symm, hp2_q2.symm]
    have hφ₀_partial : IsPartialColoring (incidenceGraph H) L P₀ φ₀ := by
      refine ⟨fun r hr ↦ ?_, fun a b ha hb hab ↦ ?_⟩
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · simpa [hφ₀_p1] using hc1
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · simpa [hφ₀_q1] using hc2
          · rcases Finset.mem_insert.mp hr with rfl | hr
            · simpa [hφ₀_p2] using hc3
            · rw [Finset.mem_singleton.mp hr]; simpa [hφ₀_q2] using hc4
      · simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          simp only [hφ₀_p1, hφ₀_q1, hφ₀_p2, hφ₀_q2] <;>
          first
          | exact absurd hab (SimpleGraph.irrefl _)
          | exact absurd hab hnot_p1_p2 | exact absurd hab.symm hnot_p1_p2
          | exact absurd hab hnot_p1_q2 | exact absurd hab.symm hnot_p1_q2
          | exact absurd hab hnot_q1_q2 | exact absurd hab.symm hnot_q1_q2
          | exact hc12 | exact hc12.symm | exact hc23 | exact hc23.symm
          | exact hc34 | exact hc34.symm
    have hpercolate : ∀ R : Finset (Incidence H), R₀ ⊆ R → R ⊂ Q →
        ∃ z ∈ Q \ R, 2 ≤ ((incidenceGraph H).neighborFinset z ∩ R).card := by
      intro R hR₀ hRQ
      by_contra! hno
      have hall_deg2 : ∀ z ∈ Q \ R, ((incidenceGraph H).neighborFinset z ∩ R).card < 2 := hno
      have hpf2_Q : pf2 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [P₀, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h)
        exacts [hf₂_ne1 (congrArg Incidence.edge h), hx1_u (congrArg Incidence.vertex h).symm,
          huv_ne (congrArg Incidence.vertex h), huv_ne (congrArg Incidence.vertex h)]⟩
      have hpf2_R : pf2 ∈ R := by
        by_contra hnot
        have hsub : ({ru, rv} : Finset (Incidence H)) ⊆
            (incidenceGraph H).neighborFinset pf2 ∩ R := by
          intro r hr
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
            incidenceAdj_def]
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨⟨fun h ↦ hf₂_ne0 (congrArg Incidence.edge h), Or.inl rfl⟩,
              hR₀ (Finset.mem_insert_self _ _)⟩
          · rw [Finset.mem_singleton.mp hr]
            exact ⟨⟨fun h ↦ huv_ne (congrArg Incidence.vertex h), Or.inr (Or.inr (Or.inr he₀))⟩,
              hR₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hru_rv] at hc
        exact absurd hc (not_le_of_gt (hall_deg2 pf2 (Finset.mem_sdiff.mpr ⟨hpf2_Q, hnot⟩)))
      let x₂' : CV := ⟨x₂, u₀.2.trans (SimpleGraph.Adj.reachable hux2.adj)⟩
      have hx2_not_pair : x₂' ∉ ({u₀, v₀} : Set CV) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hx2_u (congrArg Subtype.val h), fun h ↦ hx2_v (congrArg Subtype.val h)⟩
      let allQInR : CV → Prop := fun w ↦ ∀ p ∈ Q, p.vertex = w.1 → p ∈ R
      have hQ_at_other : ∀ w : CV, w ∉ ({u₀, v₀} : Set CV) →
          2 ≤ (Q.filter (fun p : Incidence H ↦ p.vertex = w.1)).card := fun w hw ↦ by
        have hwu : w.1 ≠ u₀.1 := fun h ↦ hw (Or.inl (Subtype.ext h))
        have hwv : w.1 ≠ v₀.1 := fun h ↦ hw (Or.inr (Subtype.ext h))
        have hfin : (H.incidenceSet w.1).Finite := H.finite_incidenceSet w.1
        have hcard3 : hfin.toFinset.card = 3 := by
          rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset, ← Graph.incidenceCount_def,
            ← H.degree_eq_incidenceCount]; exact hCV_deg w.1 w.2
        let img : Finset (Incidence H) :=
          hfin.toFinset.attach.image fun e ↦ ⟨w.1, e.1, (Set.Finite.mem_toFinset hfin).mp e.2⟩
        have himg_card : img.card = 3 := by
          rw [Finset.card_image_of_injective _
            (fun a b hab ↦ Subtype.ext (congrArg Incidence.edge hab))]
          simpa [Finset.card_attach] using hcard3
        have hle3 : 3 ≤ (Finset.univ.filter (fun p : Incidence H ↦ p.vertex = w.1)).card := by
          have hsub : img ⊆ Finset.univ.filter (fun p : Incidence H ↦ p.vertex = w.1) := by
            intro p hp; obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp; simp
          have := Finset.card_le_card hsub; omega
        have hsub_sdiff : Finset.univ.filter (fun p : Incidence H ↦ p.vertex = w.1) \ {q₁} ⊆
            Q.filter (fun p : Incidence H ↦ p.vertex = w.1) := fun p hp ↦ by
          rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter] at hp
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpP₀ ↦ ?_⟩, hp.1.2⟩
          simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hpP₀
          rcases hpP₀ with rfl | rfl | rfl | rfl
          exacts [hwu hp.1.2.symm, hp.2 rfl, hwv hp.1.2.symm, hwv hp.1.2.symm]
        have h1 := card_sdiff_ge (Finset.univ.filter (fun p : Incidence H ↦ p.vertex = w.1)) {q₁}
        simp only [Finset.card_singleton] at h1
        exact le_trans (by omega) (Finset.card_le_card hsub_sdiff)
      have hall_x2 : allQInR x₂' := by
        have hqx2_Q : qx2 ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [P₀, qx2, p₁, q₁, p₂, q₂, hx2_u, hx12.symm, hx2_v, Incidence.ext_iff]⟩
        have hqx2_R : qx2 ∈ R := by
          by_contra hnot
          have hsub : ({ru, pf2} : Finset (Incidence H)) ⊆
              (incidenceGraph H).neighborFinset qx2 ∩ R := by
            intro r hr
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
              incidenceAdj_def]
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact ⟨⟨fun h ↦ hx2_u (congrArg Incidence.vertex h),
                  Or.inr (Or.inr (Or.inl hux2.symm))⟩, hR₀ (Finset.mem_insert_self _ _)⟩
            · rw [Finset.mem_singleton.mp hr]
              exact ⟨⟨fun h ↦ hx2_u (congrArg Incidence.vertex h), Or.inr (Or.inl rfl)⟩, hpf2_R⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (fun h ↦ hf₂_ne0 (congrArg Incidence.edge h).symm)] at hc
          exact absurd hc (not_le_of_gt (hall_deg2 qx2 (Finset.mem_sdiff.mpr ⟨hqx2_Q, hnot⟩)))
        intro p hpQ hpv
        by_cases hpe : p.edge = f₂
        · exact (Incidence.ext (x := p) (y := qx2) hpv hpe) ▸ hqx2_R
        · by_contra hnot
          have hsub : ({pf2, qx2} : Finset (Incidence H)) ⊆
              (incidenceGraph H).neighborFinset p ∩ R := by
            intro r hr
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
              incidenceAdj_def]
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact ⟨⟨fun h ↦ hx2_u (hpv.symm.trans (congrArg Incidence.vertex h)),
                Or.inr (Or.inr (Or.inr (by simpa [hpv] using hux2.symm)))⟩, hpf2_R⟩
            · rw [Finset.mem_singleton.mp hr]
              exact ⟨⟨fun h ↦ hpe (congrArg Incidence.edge h), Or.inl hpv⟩, hqx2_R⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (fun h ↦ hx2_u (congrArg Incidence.vertex h).symm)] at hc
          exact absurd hc (not_le_of_gt (hall_deg2 p (Finset.mem_sdiff.mpr ⟨hpQ, hnot⟩)))
      have hstep : ∀ {a b : {w : CV // w ∉ ({u₀, v₀} : Set CV)}},
          (S.induce ({u₀, v₀}ᶜ : Set CV)).Adj a b → allQInR a.1 → allQInR b.1 := by
        intro a b hadj ha_all
        obtain ⟨h, hh⟩ := (hadj : H.Adj a.1.1 b.1.1)
        have ha_u : a.1.1 ≠ u₀.1 := fun heq ↦ a.2 (Or.inl (Subtype.ext heq))
        have ha_v : a.1.1 ≠ v₀.1 := fun heq ↦ a.2 (Or.inr (Subtype.ext heq))
        have hb_u : b.1.1 ≠ u₀.1 := fun heq ↦ b.2 (Or.inl (Subtype.ext heq))
        have hb_v : b.1.1 ≠ v₀.1 := fun heq ↦ b.2 (Or.inr (Subtype.ext heq))
        have hh_f1 : h ≠ f₁ := fun heq ↦ by
          rcases hux1.left_eq_or_eq (heq ▸ hh) with hu | hu; exacts [ha_u hu.symm, hb_u hu.symm]
        let pa : Incidence H := ⟨a.1.1, h, hh.inc_left⟩
        let pb : Incidence H := ⟨b.1.1, h, hh.inc_right⟩
        have hpa_R : pa ∈ R := ha_all pa (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [P₀, pa, p₁, q₁, p₂, q₂, ha_u, ha_v, hh_f1, Incidence.ext_iff]⟩) rfl
        have hpb_Q : pb ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp [P₀, pb, p₁, q₁, p₂, q₂, hb_u, hb_v, hh_f1, Incidence.ext_iff]⟩
        have hpb_R : pb ∈ R := by
          by_contra hnot
          have hsub : Q.filter (fun p : Incidence H ↦ p.vertex = a.1.1) ⊆
              (incidenceGraph H).neighborFinset pb ∩ R := by
            intro r hr
            rw [Finset.mem_filter] at hr
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
              incidenceAdj_def]
            exact ⟨⟨fun h ↦ hh.ne.symm ((congrArg Incidence.vertex h).trans hr.2),
              Or.inr (Or.inr (Or.inl (by simpa [hr.2] using hh.symm)))⟩, ha_all r hr.1 hr.2⟩
          exact absurd ((hQ_at_other a.1 a.2).trans (Finset.card_le_card hsub))
            (not_le_of_gt (hall_deg2 pb (Finset.mem_sdiff.mpr ⟨hpb_Q, hnot⟩)))
        intro p hpQ hpv
        by_cases hpe : p.edge = h
        · exact (Incidence.ext (x := p) (y := pb) hpv hpe) ▸ hpb_R
        · by_contra hnot
          have hsub : ({pa, pb} : Finset (Incidence H)) ⊆
              (incidenceGraph H).neighborFinset p ∩ R := by
            intro r hr
            rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, incidenceGraph_adj,
              incidenceAdj_def]
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact ⟨⟨fun h' ↦ hh.ne.symm (hpv.symm.trans (congrArg Incidence.vertex h')),
                Or.inr (Or.inr (Or.inr (by simpa [hpv] using hh.symm)))⟩, hpa_R⟩
            · rw [Finset.mem_singleton.mp hr]
              exact ⟨⟨fun h' ↦ hpe (congrArg Incidence.edge h'), Or.inl hpv⟩, hpb_R⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (fun h' ↦ hh.ne (congrArg Incidence.vertex h'))] at hc
          exact absurd hc (not_le_of_gt (hall_deg2 p (Finset.mem_sdiff.mpr ⟨hpQ, hnot⟩)))
      have hall_walk_aux : ∀ {a b : {w : CV // w ∉ ({u₀, v₀} : Set CV)}},
          (S.induce ({u₀, v₀}ᶜ : Set CV)).Walk a b → allQInR a.1 → allQInR b.1 := fun pw ↦ by
        induction pw with | nil => exact id | cons hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
      have hall_walk : ∀ w : {w : CV // w ∉ ({u₀, v₀} : Set CV)}, allQInR w.1 := fun w ↦
        let ⟨pw⟩ := hS_del_conn ⟨x₂', hx2_not_pair⟩ w; hall_walk_aux pw hall_x2
      obtain ⟨z, hzQ, hzR⟩ := Finset.not_subset.mp hRQ.not_subset
      have hzP := (Finset.mem_sdiff.mp hzQ).2
      have hz_CV := hinc_CV z
      by_cases hzu : z.vertex = u₀.1
      · have hinc : z.edge ∈ H.incidenceSet u₀.1 := hzu ▸ z.inc
        rw [hinc_u, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
        rcases hinc with he | he | he
        · exact hzR ((Incidence.ext (x := z) (y := pf2) hzu he) ▸ hpf2_R)
        · exact hzR (hR₀ ((Incidence.ext (x := z) (y := ru) hzu he) ▸ Finset.mem_insert_self _ _))
        · exact hzP (by rw [Incidence.ext (x := z) (y := p₁) hzu he]; simp [P₀])
      · by_cases hzv : z.vertex = v₀.1
        · have hinc : z.edge ∈ H.incidenceSet v₀.1 := hzv ▸ z.inc
          rw [hinc_v, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hinc
          rcases hinc with he | he | he
          · exact hzP (by rw [Incidence.ext (x := z) (y := q₂) hzv he]; simp [P₀])
          · exact hzP (by rw [Incidence.ext (x := z) (y := p₂) hzv he]; simp [P₀])
          · exact hzR (hR₀ ((Incidence.ext (x := z) (y := rv) hzv he) ▸
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · have hz_not : (⟨z.vertex, hz_CV⟩ : CV) ∉ ({u₀, v₀} : Set CV) := fun h ↦ by
            rcases h with h | h
            exacts [hzu (congrArg Subtype.val h), hzv (congrArg Subtype.val h)]
          exact hzR (hall_walk ⟨⟨z.vertex, hz_CV⟩, hz_not⟩ z hzQ rfl)
    have hperc_ind : ∀ k : ℕ, ∀ R : Finset (Incidence H), R₀ ⊆ R → R ⊆ Q →
        (Q \ R).card = k →
        ∃ φ : Incidence H → ℕ, IsPartialColoring (incidenceGraph H) L (Finset.univ \ R) φ ∧
          ∀ x ∈ P₀, φ x = φ₀ x := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro R hR₀ hRQ hk
        by_cases hk0 : k = 0
        · subst hk0
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
          have hReq : R = Q := Finset.Subset.antisymm hRQ hk
          have hcomp : Finset.univ \ R = P₀ := by rw [hReq]; ext r; simp [Q]
          exact ⟨φ₀, hcomp ▸ hφ₀_partial, fun _ _ ↦ rfl⟩
        · have hss : R ⊂ Q := Finset.ssubset_iff_subset_ne.mpr
            ⟨hRQ, fun heq ↦ hk0 (by rw [← hk, heq, Finset.sdiff_self, Finset.card_empty])⟩
          obtain ⟨z, hzQR, hz2⟩ := hpercolate R hR₀ hss
          rw [Finset.mem_sdiff] at hzQR
          let R' := insert z R
          have hR'Q : R' ⊆ Q := Finset.insert_subset hzQR.1 hRQ
          have hcard' : (Q \ R').card < k := by
            have heq : Q \ R' = (Q \ R) \ {z} := by
              ext r; simp [R', Finset.mem_sdiff, Finset.mem_insert]; tauto
            rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
              (Finset.mem_sdiff.mpr hzQR)), Finset.card_singleton, hk]; omega
          obtain ⟨φ', hφ', hagree⟩ := ih (Q \ R').card hcard' R'
            (hR₀.trans (Finset.subset_insert z R)) hR'Q rfl
          have hdisj : Disjoint ((incidenceGraph H).neighborFinset z ∩ R) (Finset.univ \ R') :=
            Finset.disjoint_left.mpr fun r hr1 hr2 ↦
              (Finset.mem_sdiff.mp hr2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hr1).2)
          obtain ⟨φ, hφ, hagree2⟩ := exists_extend_partial_of_avoiding hφ' z (by simp [R'])
            Finset.inter_subset_left hdisj (by have := hdeg_all z; have := hL z; omega)
          have hcomp : insert z (Finset.univ \ R') = Finset.univ \ R := by
            ext r; simp only [R', Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ,
              true_and, not_or]
            by_cases hrz : r = z <;> simp [hrz, hzQR.2]
          refine ⟨φ, hcomp ▸ hφ, fun x hxP ↦ ?_⟩
          have hx_not_R' : x ∈ Finset.univ \ R' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hxR' ↦ (Finset.mem_sdiff.mp (hR'Q hxR')).2 hxP⟩
          exact (hagree2 x hx_not_R').trans (hagree x hxP)
    obtain ⟨φ₁, hφ₁, hagree1⟩ := hperc_ind (Q \ R₀).card R₀ Subset.rfl hR₀_sub_Q rfl
    let S₁ := Finset.univ \ R₀
    let Pv : Finset (Incidence H) := {p₁, p₂, q₂}
    have hPv_im : Pv.image φ₁ = {c1, c3, c4} := by
      simp [Pv, Finset.image_insert, Finset.image_singleton, hagree1 p₁ (by simp [P₀]),
        hagree1 p₂ (by simp [P₀]), hagree1 q₂ (by simp [P₀]), hφ₀_p1, hφ₀_p2, hφ₀_q2]
    have hlt_rv : (((incidenceGraph H).neighborFinset rv ∩ S₁) \ Pv).card <
        (L rv \ Pv.image φ₁).card := by
      have heq : ((incidenceGraph H).neighborFinset rv ∩ S₁) \ Pv =
          (incidenceGraph H).neighborFinset rv ∩ (S₁ \ Pv) := by
        ext; simp [Finset.mem_sdiff]; tauto
      let Uv_set : Finset (Incidence H) := {ru, p₁, p₂, q₂}
      have hUv_sub : Uv_set ⊆ (incidenceGraph H).neighborFinset rv := fun r hr ↦ by
        rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def]
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ⟨hru_rv.symm, Or.inr (Or.inl rfl)⟩
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨fun h ↦ huv_ne (congrArg Incidence.vertex h).symm,
              Or.inr (Or.inr (Or.inl he₀.symm))⟩
          · rcases Finset.mem_insert.mp hr with rfl | hr
            · exact ⟨fun h ↦ hg1_0 (congrArg Incidence.edge h).symm, Or.inl rfl⟩
            · rw [Finset.mem_singleton.mp hr]
              exact ⟨fun h ↦ hg2_0 (congrArg Incidence.edge h).symm, Or.inl rfl⟩
      have hUv_disj : Disjoint Uv_set (S₁ \ Pv) := Finset.disjoint_left.mpr fun r hr hsr ↦ by
        rw [Finset.mem_sdiff] at hsr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · have hruS := hsr.1
          rw [Finset.mem_sdiff] at hruS
          exact hruS.2 (Finset.mem_insert_self _ _)
        · exact hsr.2 hr
      have hUv_card : Uv_set.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hp2_q2]
        · simp [hp1_p2, hp1_q2]
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h)
          exacts [hf₁_ne.symm (congrArg Incidence.edge h), huv_ne (congrArg Incidence.vertex h),
            huv_ne (congrArg Incidence.vertex h)]
      have hsub := card_neighborFinset_inter_le_sub rv hUv_sub hUv_disj
      rw [← heq] at hsub
      rw [hUv_card] at hsub
      have hdrv := hdeg_all rv
      rw [hPv_im]; omega
    obtain ⟨φ₂, hφ₂, hagree2⟩ := exists_extend_partial_avoiding hφ₁ rv (by
      rw [Finset.mem_sdiff]
      exact fun h ↦ h.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hlt_rv
    let S₂ := insert rv S₁
    have hP₀_im : P₀.image φ₂ = {c1, c2, c3, c4} := by
      have heq_on : ∀ x ∈ P₀, φ₂ x = φ₀ x := fun x hxP ↦ by
        have hxS : x ∈ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxR ↦
          (Finset.mem_sdiff.mp (hR₀_sub_Q hxR)).2 hxP⟩
        exact (hagree2 x hxS).trans (hagree1 x hxP)
      simp [P₀, Finset.image_insert, Finset.image_singleton, heq_on p₁ (by simp [P₀]),
        heq_on q₁ (by simp [P₀]), heq_on p₂ (by simp [P₀]), heq_on q₂ (by simp [P₀]),
        hφ₀_p1, hφ₀_q1, hφ₀_p2, hφ₀_q2]
    have hlt_ru : (((incidenceGraph H).neighborFinset ru ∩ S₂) \ P₀).card <
        (L ru \ P₀.image φ₂).card := by
      have heq : ((incidenceGraph H).neighborFinset ru ∩ S₂) \ P₀ =
          (incidenceGraph H).neighborFinset ru ∩ (S₂ \ P₀) := by
        ext; simp [Finset.mem_sdiff]; tauto
      have hP₀_sub : P₀ ⊆ (incidenceGraph H).neighborFinset ru := fun r hr ↦ by
        rw [SimpleGraph.mem_neighborFinset, incidenceGraph_adj, incidenceAdj_def]
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ⟨fun h ↦ hf₁_ne (congrArg Incidence.edge h).symm, Or.inl rfl⟩
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨fun h ↦ hx1_u (congrArg Incidence.vertex h).symm, Or.inr (Or.inr (Or.inr hux1))⟩
          · rcases Finset.mem_insert.mp hr with rfl | hr
            · exact ⟨fun h ↦ huv_ne (congrArg Incidence.vertex h), Or.inr (Or.inr (Or.inl he₀))⟩
            · rw [Finset.mem_singleton.mp hr]
              exact ⟨fun h ↦ huv_ne (congrArg Incidence.vertex h), Or.inr (Or.inr (Or.inl he₀))⟩
      have hP₀_card : P₀.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hp2_q2]
        · simp [hq1_p2, hq1_q2]
        · simp [hp1_q1, hp1_p2, hp1_q2]
      have hsub := card_neighborFinset_inter_le_sub (S := S₂ \ P₀) ru hP₀_sub
        disjoint_sdiff_self_right
      rw [← heq, hP₀_card] at hsub
      have hdru := hdeg_all ru
      rw [hP₀_im]; omega
    obtain ⟨φ₃, hφ₃, _⟩ := exists_extend_partial_avoiding hφ₂ ru (by
      rw [Finset.mem_insert, Finset.mem_sdiff]
      rintro (h | h)
      · exact hru_rv h
      · exact h.2 (Finset.mem_insert_self _ _)) hlt_ru
    have huniv : insert ru S₂ = Finset.univ := by
      ext r; simp only [Finset.mem_univ, iff_true]
      by_cases hr1 : r = ru
      · rw [hr1]; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        by_cases hr2 : r = rv
        · rw [hr2]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp [R₀, hr1, hr2]⟩)
    rw [huniv] at hφ₃
    exact ⟨φ₃, fun p ↦ hφ₃.1 p (Finset.mem_univ p), fun p q hpq ↦
      hφ₃.2 (Finset.mem_univ p) (Finset.mem_univ q) ((incidenceGraph_adj H p q).mpr hpq)⟩
  · obtain ⟨eMiss, heMiss_E, heMiss_CE⟩ :=
      Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hCE_sub, hCE_eq⟩)
    intro L hL
    obtain ⟨φ₁, hφ₁_mem, hφ₁_adj⟩ :=
      hIH CE ⟨eInit, heInit, heInit_CE⟩ (fun p ↦ L ⟨p.vertex, p.edge,
        (Graph.deleteEdges_inc.mp p.inc).1⟩) (fun p ↦ hL _)
    obtain ⟨φ₂, hφ₂_mem, hφ₂_adj⟩ :=
      hIH (E(H) \ CE) ⟨eMiss, heMiss_E, heMiss_E, heMiss_CE⟩
        (fun p ↦ L ⟨p.vertex, p.edge, (Graph.deleteEdges_inc.mp p.inc).1⟩) (fun p ↦ hL _)
    let φ : Incidence H → ℕ := fun p ↦
      if h : p.edge ∈ CE then
        φ₂ ⟨p.vertex, p.edge, Graph.deleteEdges_inc.mpr ⟨p.inc, fun hm ↦ hm.2 h⟩⟩
      else
        φ₁ ⟨p.vertex, p.edge, Graph.deleteEdges_inc.mpr ⟨p.inc, h⟩⟩
    have hCV_of_CE : ∀ p : Incidence H, p.edge ∈ CE → p.vertex ∈ CV := fun p hp ↦ by
      obtain ⟨_, w, hw, hinc⟩ := hp
      obtain ⟨z, hz⟩ := p.inc
      rcases hinc.eq_or_eq_of_isLink hz with rfl | rfl
      exacts [hw, hw.trans (SimpleGraph.Adj.reachable hz.symm.adj)]
    have hno_cross : ∀ ⦃p q : Incidence H⦄, p.edge ∈ CE → q.edge ∉ CE → ¬ IncidenceAdj H p q :=
      fun p q hp hq hadj ↦ by
        have hpCV := hCV_of_CE p hp
        rcases hadj.2 with hv | he | hl1 | hl2
        · exact hq ⟨q.edge_mem, p.vertex, hpCV, hv ▸ q.inc⟩
        · exact hq (he ▸ hp)
        · exact hq ⟨q.edge_mem, q.vertex, hpCV.trans (SimpleGraph.Adj.reachable hl1.adj), q.inc⟩
        · exact hq ⟨q.edge_mem, p.vertex, hpCV, hl2.inc_left⟩
    refine ⟨φ, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · by_cases hp : p.edge ∈ CE
      · simp only [φ, hp, ↓reduceDIte]
        exact hφ₂_mem ⟨p.vertex, p.edge, Graph.deleteEdges_inc.mpr ⟨p.inc, fun hm ↦ hm.2 hp⟩⟩
      · simp only [φ, hp, ↓reduceDIte]
        exact hφ₁_mem ⟨p.vertex, p.edge, Graph.deleteEdges_inc.mpr ⟨p.inc, hp⟩⟩
    · by_cases hp : p.edge ∈ CE <;> by_cases hq : q.edge ∈ CE
      · simp only [φ, hp, hq, ↓reduceDIte]
        apply hφ₂_adj
        refine ⟨fun heq ↦ hpq.1 (Incidence.ext
          (congrArg (Incidence.vertex (H := H.deleteEdges (E(H) \ CE))) heq)
          (congrArg (Incidence.edge (H := H.deleteEdges (E(H) \ CE))) heq)), ?_⟩
        rcases hpq.2 with hv | he | hl1 | hl2
        · exact Or.inl hv
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl (by simp [Graph.deleteEdges_isLink, hl1, hp])))
        · exact Or.inr (Or.inr (Or.inr (by simp [Graph.deleteEdges_isLink, hl2, hq])))
      · exact absurd hpq (hno_cross hp hq)
      · exact absurd hpq.symm (hno_cross hq hp)
      · simp only [φ, hp, hq, ↓reduceDIte]
        apply hφ₁_adj
        refine ⟨fun heq ↦ hpq.1 (Incidence.ext
          (congrArg (Incidence.vertex (H := H.deleteEdges CE)) heq)
          (congrArg (Incidence.edge (H := H.deleteEdges CE)) heq)), ?_⟩
        rcases hpq.2 with hv | he | hl1 | hl2
        · exact Or.inl hv
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr (Or.inl (by simp [Graph.deleteEdges_isLink, hl1, hp])))
        · exact Or.inr (Or.inr (Or.inr (by simp [Graph.deleteEdges_isLink, hl2, hq])))

private lemma isIncidenceChoosable_six_by_edgeCount {α β : Type*} :
    ∀ n : ℕ, ∀ (H : Graph α β) [Finite E(H)],
      H.Loopless → (∀ v ∈ V(H), H.degree v ≤ 3) → E(H).ncard = n →
      IsIncidenceChoosable H 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hfinE hloop hdeg hn
    have hIH : ∀ F : Set β, (E(H) ∩ F).Nonempty → IsIncidenceChoosable (H.deleteEdges F) 6 := by
      intro F hEF
      have hfin_del : Finite E(H.deleteEdges F) :=
        Set.Finite.to_subtype (E(H).toFinite.subset Set.sdiff_subset)
      have hloop_del : (H.deleteEdges F).Loopless := Graph.Loopless.anti Graph.deleteEdges_le
      have hdeg_del : ∀ v ∈ V(H.deleteEdges F), (H.deleteEdges F).degree v ≤ 3 :=
        fun v hv ↦ (deleteEdges_degree_le H F v).trans (hdeg v hv)
      have hlt : E(H.deleteEdges F).ncard < n := by
        rw [← hn, Graph.edgeSet_deleteEdges]
        obtain ⟨e, heE, heF⟩ := hEF
        exact Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun heq ↦ by
          have := heq ▸ heE; exact this.2 heF⟩) E(H).toFinite
      exact ih E(H.deleteEdges F).ncard hlt (H.deleteEdges F) hloop_del hdeg_del rfl
    by_cases hE : E(H) = ∅
    · intro L _
      refine ⟨fun p ↦ absurd (hE ▸ p.edge_mem) (Set.notMem_empty _), fun p ↦
        absurd (hE ▸ p.edge_mem) (Set.notMem_empty _), fun p ↦
        absurd (hE ▸ p.edge_mem) (Set.notMem_empty _)⟩
    · have hE_ne : E(H).Nonempty := Set.nonempty_iff_ne_empty.mpr hE
      by_cases h1 : ∃ v ∈ V(H), H.degree v = 1
      · obtain ⟨v, _, hv⟩ := h1; exact incidence_degree_one_case H hdeg v hv hIH
      by_cases h2 : ∃ v ∈ V(H), H.degree v = 2
      · obtain ⟨v, _, hv⟩ := h2; exact incidence_degree_two_case H hdeg v hv hIH
      have hdeg3 : ∀ v ∈ V(H), H.degree v = 0 ∨ H.degree v = 3 := fun v hv ↦ by
        have := hdeg v hv
        have hn1 : H.degree v ≠ 1 := fun h ↦ h1 ⟨v, hv, h⟩
        have hn2 : H.degree v ≠ 2 := fun h ↦ h2 ⟨v, hv, h⟩
        omega
      by_cases hpar : ∃ u v : α, 2 ≤ H.edgeMultiplicity u v
      · obtain ⟨u, v, hm2⟩ := hpar; exact incidence_parallel_case H hdeg3 u v hm2 hIH
      · push Not at hpar
        have hsimple : ∀ x y, H.edgeMultiplicity x y ≤ 1 := fun x y ↦ Nat.lt_succ_iff.mp (hpar x y)
        exact incidence_simple_cubic_case H hE_ne hdeg3 hsimple hIH

end KangParkProof

/-! ### Kang--Park's Theorem and Corollaries -/

section KangParkTheorem

variable {α β : Type*}

/-- Every finite-edge loopless subcubic multigraph is incidence `6`-choosable. -/
theorem isIncidenceChoosable_six_of_loopless_subcubic {H : Graph α β} [Finite E(H)]
    (hloop : H.Loopless) (hdeg : ∀ v ∈ V(H), H.degree v ≤ 3) :
    IsIncidenceChoosable H 6 :=
  isIncidenceChoosable_six_by_edgeCount E(H).ncard H hloop hdeg rfl

/-- Every finite-edge loopless subcubic multigraph has extended incidence choice number at most
`6`. -/
theorem incidenceChoiceNumberENat_le_six_of_loopless_subcubic {H : Graph α β} [Finite E(H)]
    (hloop : H.Loopless) (hdeg : ∀ v ∈ V(H), H.degree v ≤ 3) :
    incidenceChoiceNumberENat H ≤ 6 :=
  (isIncidenceChoosable_six_of_loopless_subcubic hloop hdeg).incidenceChoiceNumberENat_le

/-- Every finite-edge loopless subcubic multigraph has natural-number incidence choice number at
most `6`. -/
theorem incidenceChoiceNumber_le_six_of_loopless_subcubic {H : Graph α β} [Finite E(H)]
    (hloop : H.Loopless) (hdeg : ∀ v ∈ V(H), H.degree v ≤ 3) :
    incidenceChoiceNumber H ≤ 6 :=
  (isIncidenceChoosable_six_of_loopless_subcubic hloop hdeg).incidenceChoiceNumber_le

/-- Every finite-edge loopless subcubic multigraph admits a proper incidence `6`-coloring with
colors in `Fin 6`. -/
theorem exists_incidenceColoring_fin_six {H : Graph α β} [Finite E(H)]
    (hloop : H.Loopless) (hdeg : ∀ v ∈ V(H), H.degree v ≤ 3) :
    ∃ φ : Incidence H → Fin 6, ∀ ⦃p q : Incidence H⦄, IncidenceAdj H p q → φ p ≠ φ q := by
  have hcho := isIncidenceChoosable_six_of_loopless_subcubic hloop hdeg
  obtain ⟨φ, _, hφ_adj⟩ := hcho.exists_isIncidenceListColoring
    (fun _ ↦ (Set.univ : Set (Fin 6))) (fun _ ↦ by simp)
  exact ⟨φ, hφ_adj⟩

end KangParkTheorem

/-! ### Non-Vacuity Benchmarks: Complete Graph `K₄` and Banana `Θ₃` -/

section Witnesses

/-- Non-vacuity benchmark: the complete graph `K₄` as a multigraph is loopless and `3`-regular,
hence incidence `6`-choosable with `incidenceChoiceNumber ≤ 6`. -/
theorem isIncidenceChoosable_six_complete_fin_four :
    IsIncidenceChoosable (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) 6 ∧
      incidenceChoiceNumber (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))) ≤ 6 := by
  let K4 := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))
  have hloop : K4.Loopless := inferInstance
  have hfin : Finite E(K4) := Subtype.finite
  have hdeg : ∀ v ∈ V(K4), K4.degree v ≤ 3 := fun v _ ↦ by
    rw [Graph.degree_ofSimpleGraph, SimpleGraph.complete_graph_degree]
    decide
  exact ⟨isIncidenceChoosable_six_of_loopless_subcubic hloop hdeg,
    incidenceChoiceNumber_le_six_of_loopless_subcubic hloop hdeg⟩

/-- Tightness benchmark: the `3`-edge banana multigraph `Θ₃ = Graph.banana false true Set.univ`
on `Bool × Fin 3` has extended incidence choice number exactly `6`. -/
theorem incidenceChoiceNumberENat_banana_fin_three :
    incidenceChoiceNumberENat (Graph.banana false true (Set.univ : Set (Fin 3))) = 6 := by
  classical
  let Θ₃ : Graph Bool (Fin 3) := Graph.banana false true Set.univ
  have hloop : Θ₃.Loopless := ⟨fun e x hx ↦ by simp [Θ₃] at hx⟩
  have hfin : Finite E(Θ₃) := Subtype.finite
  cases nonempty_fintype (Incidence Θ₃)
  have hdeg : ∀ v ∈ V(Θ₃), Θ₃.degree v ≤ 3 := fun v _ ↦ by
    rw [Θ₃.degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hsub : Θ₃.incidenceSet v ⊆ Set.univ := Set.subset_univ _
    have hle := Set.ncard_le_ncard hsub Set.finite_univ
    rwa [Set.ncard_univ, Nat.card_fin] at hle
  have h6 : IsIncidenceChoosable Θ₃ 6 := isIncidenceChoosable_six_of_loopless_subcubic hloop hdeg
  have hnot5 : ¬ IsIncidenceChoosable Θ₃ 5 := by
    intro h5
    obtain ⟨φ, hφ_mem, hφ_adj⟩ := h5 (fun _ ↦ Finset.range 5) (fun _ ↦ by simp)
    have hinj : Function.Injective φ := fun p q hpq ↦ by
      by_contra hne
      have hadj : IncidenceAdj Θ₃ p q := by
        refine ⟨hne, ?_⟩
        by_cases hv : p.vertex = q.vertex
        · exact Or.inl hv
        · refine Or.inr (Or.inr (Or.inl ?_))
          cases hpx : p.vertex <;> cases hqx : q.vertex
          · exact absurd (hpx.trans hqx.symm) hv
          · simp [Θ₃]
          · simp [Θ₃]
          · exact absurd (hpx.trans hqx.symm) hv
      exact hφ_adj hadj hpq
    have hf : Function.Injective (fun p : Incidence Θ₃ ↦ (⟨φ p, hφ_mem p⟩ : Finset.range 5)) :=
      fun p q h ↦ hinj (congrArg Subtype.val h)
    have hcard_le : Fintype.card (Incidence Θ₃) ≤ Fintype.card (Finset.range 5) :=
      Fintype.card_le_of_injective _ hf
    let g : Bool × Fin 3 → Incidence Θ₃ := fun ⟨b, i⟩ ↦
      ⟨b, i, by cases b <;> simp [Θ₃]⟩
    have hg_inj : Function.Injective g := fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h ↦
      Prod.ext (congrArg Incidence.vertex h) (congrArg Incidence.edge h)
    have h6_le : 6 ≤ Fintype.card (Incidence Θ₃) := by
      simpa using Fintype.card_le_of_injective g hg_inj
    have h5_eq : Fintype.card (Finset.range 5) = 5 := by simp
    omega
  exact incidenceChoiceNumberENat_eq_succ_iff.mpr ⟨h6, hnot5⟩

/-- Tightness benchmark: the `3`-edge banana multigraph `Θ₃` has natural-number incidence choice
number equal to `6`. -/
theorem incidenceChoiceNumber_banana_fin_three :
    incidenceChoiceNumber (Graph.banana false true (Set.univ : Set (Fin 3))) = 6 := by
  rw [incidenceChoiceNumber_def, incidenceChoiceNumberENat_banana_fin_three]
  rfl

end Witnesses

end Papers.arxiv_2610_09565
