module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   "Connectivity Bounds for GHZ Graphs", arXiv:2610.22190 (v1),
   https://arxiv.org/abs/2610.22190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Ghz.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2610_22190.Basic

import PaperLib.Combinatorics.SimpleGraph.Ghz.Bogdanov
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Papers.arxiv_2610_22190.ParallelReduction
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Incidence.Basic
import TauCeti.Combinatorics.Graph.Matching.Basic

/-!
# Maximum Neighbor-Degree Bounds for GHZ Multigraphs

This module formalizes Section 3 (`max_deg_two`, `maximum_degree_3`, `max_deg_atleast_four`,
and `thm:max_degree`) of L. Sunil Chandran and Rishikesh Gajjala, "Connectivity Bounds for GHZ
Graphs" (arXiv:2610.22190v1).

## Main declarations

* `max_deg_two`: if `4 < V(G).ncard` and every color class has maximum degree at most `2` in a
  GHZ multigraph `(G, c, w)`, then `G.ghzDimension c ≤ 2`.
* `maximum_degree_3`: if `4 < V(G).ncard` and `maxNeighborDegree G ≤ 3`, then
  `G.matchingIndex ≤ 2`.
* `max_deg_atleast_four`: if `4 < V(G).ncard` and `4 ≤ maxNeighborDegree G`, then
  `G.matchingIndex ≤ maxNeighborDegree G - 2`.
* `thm_max_degree`: combined maximum neighbor-degree theorem.
* `matchingIndex_le_ncard_sub_three`: for every finite loopless multigraph `G` with
  `4 < V(G).ncard`, `G.matchingIndex ≤ V(G).ncard - 3`.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u v

section MaxDegreeBounds

variable {V : Type u} {E : Type v}

private theorem unique_pm_of_connected_incidenceCount_le_two_aux :
    ∀ n : ℕ, ∀ (H : Graph V E) [H.Loopless] [Finite V(H)] [Finite E(H)],
      V(H).ncard = n → H.Connected → (∀ v ∈ V(H), H.incidenceCount v ≤ 2) →
      (∃ v₀ ∈ V(H), H.incidenceCount v₀ ≤ 1) →
      ∀ {M₁ M₂ : Set E(H)}, H.IsPerfectMatching M₁ → H.IsPerfectMatching M₂ → M₁ = M₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ _ hn hconn hdeg ⟨v₀, hv₀, hv₀_deg⟩ M₁ M₂ hM₁ hM₂
    obtain ⟨e₁, he₁M₁, he₁v₀⟩ := (Graph.isPerfectMatching_def.1 hM₁).2 ⟨v₀, hv₀⟩
    obtain ⟨e₂, he₂M₂, he₂v₀⟩ := (Graph.isPerfectMatching_def.1 hM₂).2 ⟨v₀, hv₀⟩
    rw [H.incidenceCount_def v₀] at hv₀_deg
    have he_eq : e₁ = e₂ := Subtype.ext <|
      (Set.ncard_le_one_iff (H.finite_incidenceSet v₀)).1 hv₀_deg
        ((H.mem_incidenceSet v₀ e₁.1).2 he₁v₀) ((H.mem_incidenceSet v₀ e₂.1).2 he₂v₀)
    subst he_eq
    obtain ⟨u₀, hlink⟩ := he₁v₀
    have hu₀ : u₀ ∈ V(H) := hlink.right_mem
    have hv₀u₀ : v₀ ≠ u₀ := hlink.ne
    let H' := H.deleteVerts {v₀, u₀}
    have hH'H : H' ≤ H := Graph.deleteVerts_le
    have hV' : V(H') = V(H) \ {v₀, u₀} := H.vertexSet_deleteVerts {v₀, u₀}
    have hV'fin : V(H').Finite := (Set.toFinite V(H)).subset hH'H.vertexSet_mono
    have hV'ncard : V(H').ncard + 2 = n := by
      rw [hV', ← Set.ncard_pair hv₀u₀, ← hn]
      exact Set.ncard_sdiff_add_ncard_of_subset (Set.pair_subset hv₀ hu₀) (Set.toFinite V(H))
    have hedge_H' : ∀ {M : Set E(H)}, H.IsMatching M → e₁ ∈ M →
        ∀ {e : E(H)}, e ∈ M → e ≠ e₁ → ∀ {x y : V}, H.IsLink e.1 x y → H'.IsLink e.1 x y := by
      intro M hM he₁M e heM hee₁ x y hxy
      refine (Graph.deleteVerts_isLink H {v₀, u₀}).2 ⟨hxy, ?_, ?_⟩
      · rintro (rfl | rfl)
        · exact hee₁ (hM.eq_of_inc heM he₁M hxy.inc_left hlink.inc_left)
        · exact hee₁ (hM.eq_of_inc heM he₁M hxy.inc_left hlink.inc_right)
      · rintro (rfl | rfl)
        · exact hee₁ (hM.eq_of_inc heM he₁M hxy.inc_right hlink.inc_left)
        · exact hee₁ (hM.eq_of_inc heM he₁M hxy.inc_right hlink.inc_right)
    have hcomp_eq : ∀ C : H'.ConnectedComponent,
        ({e : E(C.1) | Set.inclusion (C.property.le.trans hH'H).edgeSet_mono e ∈ M₁} :
          Set E(C.1)) =
        {e : E(C.1) | Set.inclusion (C.property.le.trans hH'H).edgeSet_mono e ∈ M₂} := by
      intro C
      let K := C.1
      have hKH' : K ≤ H' := C.property.le
      have hHK : K ≤ H := hKH'.trans hH'H
      have : K.Loopless := ⟨fun e x hx ↦ H.not_isLoopAt e x (hx.mono hHK)⟩
      have : Finite V(K) := ((Set.toFinite V(H)).subset hHK.vertexSet_mono).to_subtype
      have : Finite E(K) := ((Set.toFinite E(H)).subset hHK.edgeSet_mono).to_subtype
      have hVK_lt : V(K).ncard < n := by
        have hle : V(K).ncard ≤ V(H').ncard := Set.ncard_le_ncard hKH'.vertexSet_mono hV'fin
        omega
      have hdegK : ∀ v ∈ V(K), K.incidenceCount v ≤ 2 := by
        intro v hvK
        have hsub : K.incidenceSet v ⊆ H.incidenceSet v := fun e he ↦
          (H.mem_incidenceSet v e).2 (Graph.Inc.mono hHK ((K.mem_incidenceSet v e).1 he))
        have hle : K.incidenceCount v ≤ H.incidenceCount v := by
          rw [K.incidenceCount_def, H.incidenceCount_def]
          exact Set.ncard_le_ncard hsub (H.finite_incidenceSet v)
        exact hle.trans (hdeg v (hHK.vertexSet_mono hvK))
      have hle1K : ∃ w₀ ∈ V(K), K.incidenceCount w₀ ≤ 1 := by
        have hex : ∃ e w, H.Inc e w ∧ w ∈ V(K) ∧ e ∉ E(K) := by
          by_contra! hclosed
          have hKclosed : K ≤c H := Graph.IsClosedSubgraph.mk' hHK hclosed
          have hKeq : K = H := hconn.ext_of_isClosedSubgraph hKclosed C.property.nonempty
          have hv₀K : v₀ ∈ V(K) := hKeq ▸ hv₀
          have hv₀H' : v₀ ∈ V(H') := hKH'.vertexSet_mono hv₀K
          rw [hV'] at hv₀H'
          exact hv₀H'.2 (Or.inl rfl)
        obtain ⟨e_cross, w₀, he_inc, hw₀K, he_notK⟩ := hex
        refine ⟨w₀, hw₀K, ?_⟩
        have hsub : K.incidenceSet w₀ ⊆ H.incidenceSet w₀ \ {e_cross} := by
          intro e he
          have heK : K.Inc e w₀ := (K.mem_incidenceSet w₀ e).1 he
          exact ⟨(H.mem_incidenceSet w₀ e).2 (Graph.Inc.mono hHK heK),
            fun h ↦ he_notK (h ▸ heK.edge_mem)⟩
        have hle : K.incidenceCount w₀ ≤ (H.incidenceSet w₀ \ {e_cross}).ncard := by
          rw [K.incidenceCount_def]
          exact Set.ncard_le_ncard hsub (H.finite_incidenceSet w₀).sdiff
        rw [Set.ncard_sdiff_singleton_of_mem ((H.mem_incidenceSet w₀ e_cross).2 he_inc),
          ← H.incidenceCount_def w₀] at hle
        have hw₀deg : H.incidenceCount w₀ ≤ 2 := hdeg w₀ (hHK.vertexSet_mono hw₀K)
        omega
      let ιK := Set.inclusion hHK.edgeSet_mono
      have hpmK : ∀ {M : Set E(H)}, H.IsPerfectMatching M → e₁ ∈ M →
          K.IsPerfectMatching {e : E(K) | ιK e ∈ M} := by
        intro M hM he₁M
        have hmatch := (Graph.isPerfectMatching_def.1 hM).1
        refine Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦ ?_⟩
        · intro e he x hx
          exact hmatch.not_isLoopAt he x (hx.mono hHK)
        · intro e he f hf hef x ⟨hex, hfx⟩
          exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
            (Graph.Inc.mono hHK hex) (Graph.Inc.mono hHK hfx)))
        · have hxH : x.1 ∈ V(H) := hHK.vertexSet_mono x.2
          have hxH' : x.1 ∈ V(H') := hKH'.vertexSet_mono x.2
          rw [hV'] at hxH'
          obtain ⟨e, heM, hex⟩ := (Graph.isPerfectMatching_def.1 hM).2 ⟨x.1, hxH⟩
          have hee₁ : e ≠ e₁ := by
            rintro rfl
            rcases hex.eq_or_eq_of_isLink hlink with h | h
            · exact hxH'.2 (Or.inl h)
            · exact hxH'.2 (Or.inr h)
          obtain ⟨y, hxy⟩ := hex
          have hxy' : H'.IsLink e.1 x.1 y := hedge_H' hmatch he₁M heM hee₁ hxy
          have heK : e.1 ∈ E(K) := C.property.isClosedSubgraph.closed hxy'.inc_left x.2
          have hKxy : K.IsLink e.1 x.1 y := (hKH'.isLink_iff heK).2 hxy'
          exact ⟨⟨e.1, heK⟩, heM, hKxy.inc_left⟩
      exact ih V(K).ncard hVK_lt K rfl C.property.connected hdegK hle1K
        (hpmK hM₁ he₁M₁) (hpmK hM₂ he₂M₂)
    have hM_sub : ∀ {A B : Set E(H)}, H.IsPerfectMatching A → e₁ ∈ A → e₁ ∈ B →
        (∀ C : H'.ConnectedComponent, ∀ (e : E(C.1)),
          (⟨e.1, (C.property.le.trans hH'H).edgeSet_mono e.2⟩ : E(H)) ∈ A ↔
          (⟨e.1, (C.property.le.trans hH'H).edgeSet_mono e.2⟩ : E(H)) ∈ B) →
        A ⊆ B := by
      intro A B hA he₁A he₁B hcomp e heA
      by_cases hee₁ : e = e₁
      · exact hee₁ ▸ he₁B
      · obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet e.2
        have hxy' : H'.IsLink e.1 x y :=
          hedge_H' (Graph.isPerfectMatching_def.1 hA).1 he₁A heA hee₁ hxy
        have hxH' : x ∈ V(H') := hxy'.left_mem
        let C := H'.connectedComponentOf x hxH'
        have hxC : x ∈ V(C.1) := H'.mem_vertexSet_connectedComponentOf_self hxH'
        have heC : e.1 ∈ E(C.1) := C.property.isClosedSubgraph.closed hxy'.inc_left hxC
        exact (hcomp C ⟨e.1, heC⟩).1 heA
    exact Set.Subset.antisymm
      (hM_sub hM₁ he₁M₁ he₂M₂ fun C e ↦ Set.ext_iff.1 (hcomp_eq C) e)
      (hM_sub hM₂ he₂M₂ he₁M₁ fun C e ↦ (Set.ext_iff.1 (hcomp_eq C) e).symm)

private theorem unique_pm_of_connected_incidenceCount_le_two
    (H : Graph V E) [H.Loopless] [Finite V(H)] [Finite E(H)]
    (hconn : H.Connected) (hdeg : ∀ v ∈ V(H), H.incidenceCount v ≤ 2)
    (hle1 : ∃ v₀ ∈ V(H), H.incidenceCount v₀ ≤ 1)
    {M₁ M₂ : Set E(H)} (hM₁ : H.IsPerfectMatching M₁) (hM₂ : H.IsPerfectMatching M₂) :
    M₁ = M₂ :=
  unique_pm_of_connected_incidenceCount_le_two_aux V(H).ncard H rfl hconn hdeg hle1 hM₁ hM₂

private theorem color_eq_of_mem_edgeSet_colorSubgraph
    (G : Graph V E) (c : E → ℕ) (S : Set V) (i : ℕ) {e : E}
    (he : e ∈ E(colorSubgraph G c S i)) : c e = i := by
  obtain ⟨_, _, hxy⟩ := (colorSubgraph G c S i).exists_isLink_of_mem_edgeSet he
  exact ((colorSubgraph_isLink_iff G c S i).1 hxy).2.2.2

/-- Lemma (`max_deg_two`): in a finite loopless GHZ multigraph `(G, c, w)` with
`4 < V(G).ncard`, if every color class has maximum degree at most `2`, then
`G.ghzDimension c ≤ 2`. -/
theorem max_deg_two (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) {c : E → ℕ} {w : E → ℂ} (hghz : G.IsGhzGraph c w)
    (hdeg : ∀ i : ℕ, maxColorDegree G c i ≤ 2) :
    G.ghzDimension c ≤ 2 := by
  classical
  let G' := pruneRedundantColors G c
  have hG'G : G' ≤ G := pruneRedundantColors_le G c
  have hV' : V(G') = V(G) := vertexSet_pruneRedundantColors G c
  have : G'.Loopless := ⟨fun e x hx ↦ G.not_isLoopAt e x (hx.mono hG'G)⟩
  have : Finite V(G') := by rw [hV']; infer_instance
  have : Finite E(G') := ((Set.toFinite E(G)).subset hG'G.edgeSet_mono).to_subtype
  have hghz' : G'.IsGhzGraph c w := pruneRedundantColors_isGhzGraph G hghz
  rw [← pruneRedundantColors_ghzDimension G hghz]
  by_cases hno : ∀ M : Set E(G'), (hM : G'.IsPerfectMatching M) →
      Graph.IsMonochromaticColoring (G'.inheritedColoring c hM)
  · exact Graph.ghzDimension_le_two_of_no_nonmonochromatic_matching (by rw [hV']; exact hV) hno
  · push Not at hno
    obtain ⟨M, hM, hnonmono⟩ := hno
    let vc := G'.inheritedColoring c hM
    have hcw0 : G'.coloringWeight c w vc = 0 := hghz'.nonmonochromatic_weight_eq_zero hnonmono
    have := Fintype.ofFinite V(G')
    let C : Finset ℕ := Finset.univ.image vc
    have hprod0 : ∏ i ∈ C,
        inducedColoringWeight G' c w {v : V | ∃ hv : v ∈ V(G'), vc ⟨v, hv⟩ = i} i = 0 := by
      rw [← coloringWeight_eq_prod_inducedColoringWeight G' c w vc C
        (fun v ↦ Finset.mem_image_of_mem vc (Finset.mem_univ v))]
      exact hcw0
    obtain ⟨i, hiC, hi0⟩ := Finset.prod_eq_zero_iff.1 hprod0
    let S : Set V := {v : V | ∃ hv : v ∈ V(G'), vc ⟨v, hv⟩ = i}
    have hSV : S ⊆ V(G') := fun _ ⟨hv, _⟩ ↦ hv
    obtain ⟨v_i, _, hvi⟩ := Finset.mem_image.1 hiC
    obtain ⟨e_i, _, _, hcei⟩ := (G'.inheritedColoring_eq_iff c hM v_i i).1 hvi
    have hnored : ¬ IsRedundantColor G' c i := by
      have hnr := pruneRedundantColors_no_redundant_color G c e_i.2
      rwa [hcei] at hnr
    rw [isRedundantColor_def] at hnored
    have hfeas_i : (G'.matchingsOfColoring c (fun _ ↦ i)).Nonempty :=
      Set.nonempty_iff_ne_empty.2 hnored
    have hcw_i : inducedColoringWeight G' c w V(G') i = 1 := by
      rw [inducedColoringWeight_vertexSet]
      exact hghz'.monochromatic_weight_eq_one hfeas_i (Graph.isMonochromaticColoring_const _ i)
    let H_S := colorSubgraph G' c S i
    have := finite_edgeSet_induce G' S
    have hH_S_ind : H_S ≤ G'.induce S := by
      dsimp only [H_S]
      rw [colorSubgraph_def]
      exact Graph.restrict_le
    have : Finite E(H_S) := ((Set.toFinite E(G'.induce S)).subset hH_S_ind.edgeSet_mono).to_subtype
    have : Finite V(H_S) := by
      rw [vertexSet_colorSubgraph]
      exact ((Set.toFinite V(G')).subset hSV).to_subtype
    have := Fintype.ofFinite H_S.ConnectedComponent
    have hprodK0 : ∏ K : H_S.ConnectedComponent, inducedColoringWeight G' c w V(K.1) i = 0 := by
      rw [← inducedColoringWeight_eq_prod_components G' c w S i]
      exact hi0
    obtain ⟨K, _, hK0⟩ := Finset.prod_eq_zero_iff.1 hprodK0
    let P : Set V := V(K.1)
    have hKH_S : K.1 ≤ H_S := K.property.le
    have hPS : P ⊆ S := vertexSet_colorSubgraph G' c S i ▸ hKH_S.vertexSet_mono
    have hPV : P ⊆ V(G') := hPS.trans hSV
    have hKG' : K.1 ≤ G' := hKH_S.trans (hH_S_ind.trans (G'.induce_le hSV))
    have : K.1.Loopless := ⟨fun e x hx ↦ G'.not_isLoopAt e x (hx.mono hKG')⟩
    have : Finite V(K.1) := ((Set.toFinite V(G')).subset hPV).to_subtype
    have : Finite E(K.1) := ((Set.toFinite E(G')).subset hKG'.edgeSet_mono).to_subtype
    by_cases hcross : ∃ e x y, G'.IsLink e x y ∧ x ∈ P ∧ y ∈ V(G') \ P ∧ c e = i
    · obtain ⟨e_out, v₀, u_out, hlink_out, hv₀P, ⟨_, hu_notP⟩, hce_out⟩ := hcross
      have hdeg_le2 : ∀ v ∈ V(K.1), K.1.incidenceCount v ≤ 2 := by
        intro v hvP
        have hsub : K.1.incidenceSet v ⊆ {e ∈ G.incidenceSet v | c e = i} := by
          intro e he
          have heK : K.1.Inc e v := (K.1.mem_incidenceSet v e).1 he
          have heG : G.Inc e v := Graph.Inc.mono (hKG'.trans hG'G) heK
          have hce : c e = i :=
            color_eq_of_mem_edgeSet_colorSubgraph G' c S i (hKH_S.edgeSet_mono heK.edge_mem)
          exact ⟨(G.mem_incidenceSet v e).2 heG, hce⟩
        have hle : K.1.incidenceCount v ≤ colorDegree G c i v := by
          rw [K.1.incidenceCount_def, colorDegree_def]
          exact Set.ncard_le_ncard hsub ((G.finite_incidenceSet v).subset fun _ h ↦ h.1)
        exact hle.trans ((colorDegree_le_maxColorDegree G c i (hG'G.vertexSet_mono (hPV hvP))).trans
          (hdeg i))
      have hdeg_le1 : ∃ w₀ ∈ V(K.1), K.1.incidenceCount w₀ ≤ 1 := by
        refine ⟨v₀, hv₀P, ?_⟩
        let E_i : Set E := {e ∈ G.incidenceSet v₀ | c e = i}
        have hEi_fin : E_i.Finite :=
          (G.finite_incidenceSet v₀).subset (fun _ h ↦ h.1)
        have he_out_in : e_out ∈ E_i :=
          ⟨(G.mem_incidenceSet v₀ e_out).2 (Graph.Inc.mono hG'G hlink_out.inc_left), hce_out⟩
        have he_out_not : e_out ∉ K.1.incidenceSet v₀ := by
          intro he
          obtain ⟨y, hy⟩ := (K.1.mem_incidenceSet v₀ e_out).1 he
          have hy' : G'.IsLink e_out v₀ y := hy.mono hKG'
          have hyu : y = u_out := (hlink_out.right_unique hy').symm
          exact hu_notP (hyu ▸ hy.right_mem)
        have hsub : K.1.incidenceSet v₀ ⊆ E_i \ {e_out} := by
          intro e he
          have heK : K.1.Inc e v₀ := (K.1.mem_incidenceSet v₀ e).1 he
          have heG : G.Inc e v₀ := Graph.Inc.mono (hKG'.trans hG'G) heK
          have hce : c e = i :=
            color_eq_of_mem_edgeSet_colorSubgraph G' c S i (hKH_S.edgeSet_mono heK.edge_mem)
          exact ⟨⟨(G.mem_incidenceSet v₀ e).2 heG, hce⟩, fun h ↦ he_out_not (h ▸ he)⟩
        have hle : K.1.incidenceCount v₀ ≤ (E_i \ {e_out}).ncard := by
          rw [K.1.incidenceCount_def]
          exact Set.ncard_le_ncard hsub hEi_fin.sdiff
        rw [Set.ncard_sdiff_singleton_of_mem he_out_in] at hle
        have hEi_le : E_i.ncard ≤ 2 := by
          rw [← colorDegree_def]
          exact (colorDegree_le_maxColorDegree G c i (hG'G.vertexSet_mono (hPV hv₀P))).trans
            (hdeg i)
        omega
      let ιKG' := Set.inclusion hKG'.edgeSet_mono
      let M_K : Set E(K.1) := {e : E(K.1) | ιKG' e ∈ M}
      have hM_K : K.1.IsPerfectMatching M_K := by
        have hmatch := (Graph.isPerfectMatching_def.1 hM).1
        refine Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦ ?_⟩
        · intro e he x hx
          exact hmatch.not_isLoopAt he x (hx.mono hKG')
        · intro e he f hf hef x ⟨hex, hfx⟩
          exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
            (Graph.Inc.mono hKG' hex) (Graph.Inc.mono hKG' hfx)))
        · obtain ⟨hxG', hvcx⟩ := hPS x.2
          obtain ⟨e, heM, hex, hce⟩ := (G'.inheritedColoring_eq_iff c hM ⟨x.1, hxG'⟩ i).1 hvcx
          obtain ⟨y, hxy⟩ := hex
          have hyG' : y ∈ V(G') := hxy.right_mem
          have hvcy : vc ⟨y, hyG'⟩ = i :=
            (G'.inheritedColoring_eq_iff c hM ⟨y, hyG'⟩ i).2 ⟨e, heM, hxy.inc_right, hce⟩
          have hyS : y ∈ S := ⟨hyG', hvcy⟩
          have hxy_HS : H_S.IsLink e.1 x.1 y :=
            (colorSubgraph_isLink_iff G' c S i).2 ⟨hxy, hPS x.2, hyS, hce⟩
          have heK : e.1 ∈ E(K.1) := K.property.isClosedSubgraph.closed hxy_HS.inc_left x.2
          have hxy_K : K.1.IsLink e.1 x.1 y := (hKH_S.isLink_iff heK).2 hxy_HS
          exact ⟨⟨e.1, heK⟩, heM, hxy_K.inc_left⟩
      have hKP : K.1 ≤ G'.induce P :=
        ⟨fun _ h ↦ h, fun _ _ _ h ↦ ⟨h.mono hKG', h.left_mem, h.right_mem⟩⟩
      let ιKP := Set.inclusion hKP.edgeSet_mono
      let M_P : Set E(G'.induce P) := ιKP '' M_K
      have hsingle : (G'.induce P).matchingsOfColoring c (fun _ ↦ i) = {M_P} := by
        ext N
        rw [Set.mem_singleton_iff]
        refine ⟨fun hN ↦ ?_, fun hN ↦ ?_⟩
        · rw [Graph.mem_matchingsOfColoring_iff] at hN
          have hmatchN := (Graph.isPerfectMatching_def.1 hN.1).1
          let N_K : Set E(K.1) := {e : E(K.1) | ιKP e ∈ N}
          have himg : ιKP '' N_K = N := by
            ext e
            refine ⟨fun ⟨_, hf, h⟩ ↦ h ▸ hf, fun heN ↦ ?_⟩
            obtain ⟨x, y, hxy⟩ := (G'.induce P).exists_isLink_of_mem_edgeSet e.2
            have hxP : x ∈ P := hxy.left_mem
            have hyP : y ∈ P := hxy.right_mem
            obtain ⟨f, hfN, hfx, hcf⟩ := hN.2 ⟨x, hxP⟩
            have hef : e = f := hmatchN.eq_of_inc heN hfN hxy.inc_left hfx
            have hce : c e.1 = i := hef ▸ hcf
            have hxy_HS : H_S.IsLink e.1 x y :=
              (colorSubgraph_isLink_iff G' c S i).2 ⟨hxy.1, hPS hxP, hPS hyP, hce⟩
            have heK : e.1 ∈ E(K.1) := K.property.isClosedSubgraph.closed hxy_HS.inc_left hxP
            exact ⟨⟨e.1, heK⟩, heN, rfl⟩
          have hN_K : K.1.IsPerfectMatching N_K := by
            refine Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun x ↦ ?_⟩
            · intro e he x hx
              exact hmatchN.not_isLoopAt he x (hx.mono hKP)
            · intro e he f hf hef x ⟨hex, hfx⟩
              exact hef (Set.inclusion_injective _ (hmatchN.eq_of_inc he hf
                (Graph.Inc.mono hKP hex) (Graph.Inc.mono hKP hfx)))
            · obtain ⟨e, heN, hex, _⟩ := hN.2 x
              obtain ⟨y, hxy⟩ := hex
              have hyP : y ∈ P := hxy.right_mem
              obtain ⟨f, hfN, hfx, hcf⟩ := hN.2 x
              have hef : e = f := hmatchN.eq_of_inc heN hfN ⟨y, hxy⟩ hfx
              have hce : c e.1 = i := hef ▸ hcf
              have hxy_HS : H_S.IsLink e.1 x.1 y :=
                (colorSubgraph_isLink_iff G' c S i).2 ⟨hxy.1, hPS x.2, hPS hyP, hce⟩
              have heK : e.1 ∈ E(K.1) := K.property.isClosedSubgraph.closed hxy_HS.inc_left x.2
              have hxy_K : K.1.IsLink e.1 x.1 y := (hKH_S.isLink_iff heK).2 hxy_HS
              exact ⟨⟨e.1, heK⟩, heN, hxy_K.inc_left⟩
          have hNK_eq : N_K = M_K :=
            unique_pm_of_connected_incidenceCount_le_two K.1 K.property.connected
              hdeg_le2 hdeg_le1 hN_K hM_K
          rw [← himg, hNK_eq]
        · subst hN
          rw [Graph.mem_matchingsOfColoring_iff]
          refine ⟨(Graph.isPerfectMatching_def.1 hM_K).1.image_inclusion hKP |> fun hm ↦
            Graph.isPerfectMatching_def.2 ⟨hm, fun x ↦ ?_⟩, fun x ↦ ?_⟩
          · obtain ⟨e, heMK, hex⟩ := (Graph.isPerfectMatching_def.1 hM_K).2 x
            exact ⟨ιKP e, ⟨e, heMK, rfl⟩, Graph.Inc.mono hKP hex⟩
          · obtain ⟨e, heMK, hex⟩ := (Graph.isPerfectMatching_def.1 hM_K).2 x
            exact ⟨ιKP e, ⟨e, heMK, rfl⟩, Graph.Inc.mono hKP hex,
              color_eq_of_mem_edgeSet_colorSubgraph G' c S i (hKH_S.edgeSet_mono e.2)⟩
      have := finite_edgeSet_induce G' P
      have hne0 : inducedColoringWeight G' c w P i ≠ 0 := by
        rw [inducedColoringWeight_def, (G'.induce P).coloringWeight_eq_single c w hsingle]
        exact (G'.induce P).matchingWeight_ne_zero
          (fun e he ↦ hghz'.weight_ne_zero ((G'.induce_le hPV).edgeSet_mono he)) M_P
      exact absurd hK0 hne0
    · push Not at hcross
      have hunion : P ∪ (V(G') \ P) = V(G') := Set.union_sdiff_cancel hPV
      have hprod1 : inducedColoringWeight G' c w V(G') i = 0 := by
        rw [← hunion, inducedColoringWeight_union_of_no_cross_edge G' c w
          disjoint_sdiff_self_right hcross, hK0, zero_mul]
      rw [hcw_i] at hprod1
      exact absurd hprod1 one_ne_zero

private theorem three_add_sub_one_le_maxNeighborDegree
    (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) {k : ℕ} (hk3 : 3 ≤ k) (hk : k ≤ G.matchingIndex) :
    3 + (k - 1) ≤ maxNeighborDegree G := by
  classical
  obtain ⟨c, w, hghz, hdim⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
  let H₀ := parallelReduceGraph G c w
  let c₀ := parallelReduceColor (V := V)
  let w₀ := parallelReduceWeight G c w
  have : H₀.Loopless := parallelReduceGraph_loopless G c w
  have : Finite V(H₀) := parallelReduceGraph_finite_vertices G c w
  have : Finite E(H₀) := parallelReduceGraph_finite_edges G c w
  have hghz₀ : H₀.IsGhzGraph c₀ w₀ := parallelReduce_isGhzGraph G hghz
  have hdim₀ : H₀.ghzDimension c₀ = G.ghzDimension c := parallelReduce_ghzDimension G hghz
  have hΔ₀ : maxNeighborDegree H₀ ≤ maxNeighborDegree G := parallelReduce_maxNeighborDegree_le G c w
  let G₁ := pruneRedundantColors H₀ c₀
  have hG₁H₀ : G₁ ≤ H₀ := pruneRedundantColors_le H₀ c₀
  have hV₁ : V(G₁) = V(G) :=
    (vertexSet_pruneRedundantColors H₀ c₀).trans (vertexSet_parallelReduceGraph G c w)
  have : G₁.Loopless := ⟨fun e x hx ↦ H₀.not_isLoopAt e x (hx.mono hG₁H₀)⟩
  have : Finite V(G₁) := by rw [hV₁]; infer_instance
  have : Finite E(G₁) := ((Set.toFinite E(H₀)).subset hG₁H₀.edgeSet_mono).to_subtype
  have hghz₁ : G₁.IsGhzGraph c₀ w₀ := pruneRedundantColors_isGhzGraph H₀ hghz₀
  have hdim₁ : G₁.ghzDimension c₀ = G.ghzDimension c :=
    (pruneRedundantColors_ghzDimension H₀ hghz₀).trans hdim₀
  have hΔ₁ : maxNeighborDegree G₁ ≤ maxNeighborDegree G :=
    (maxNeighborDegree_mono hG₁H₀).trans hΔ₀
  have huniq₁ : ∀ e₁ e₂ x y, G₁.IsLink e₁ x y → G₁.IsLink e₂ x y → c₀ e₁ = c₀ e₂ → e₁ = e₂ :=
    fun _ _ _ _ h1 h2 hc ↦
      parallelReduceGraph_unique_color G c w (h1.mono hG₁H₀) (h2.mono hG₁H₀) hc
  have hnored₁ : ∀ e ∈ E(G₁), ¬ IsRedundantColor G₁ c₀ (c₀ e) :=
    fun e he ↦ pruneRedundantColors_no_redundant_color H₀ c₀ he
  have hnot_le2 : ¬ ∀ i : ℕ, maxColorDegree G₁ c₀ i ≤ 2 := by
    intro hle2
    have hle := max_deg_two G₁ (by rw [hV₁]; exact hV) hghz₁ hle2
    omega
  push Not at hnot_le2
  obtain ⟨i₁, hi₁⟩ := hnot_le2
  rw [maxColorDegree_def] at hi₁
  have hV₁_ne : V(G₁).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hV₁]; omega)
  obtain ⟨u, hu, hdu⟩ :=
    Nat.sSup_mem (hV₁_ne.image (colorDegree G₁ c₀ i₁)) ((Set.toFinite V(G₁)).image _).bddAbove
  have hdu3 : 3 ≤ colorDegree G₁ c₀ i₁ u := by omega
  let C_set : Set ℕ := {j : ℕ | (G₁.matchingsOfColoring c₀ (fun _ ↦ j)).Nonempty}
  have hi₁_mem : i₁ ∈ C_set := by
    have hne_E : {e ∈ G₁.incidenceSet u | c₀ e = i₁}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [← colorDegree_def]; omega)
    obtain ⟨e₀, he₀_inc, he₀_col⟩ := hne_E
    have hnr := hnored₁ e₀ ((G₁.mem_incidenceSet u e₀).1 he₀_inc).edge_mem
    rw [he₀_col, isRedundantColor_def] at hnr
    exact Set.nonempty_iff_ne_empty.2 hnr
  have hC_card : C_set.ncard = G₁.ghzDimension c₀ :=
    (G₁.ghzDimension_eq_ncard_colors c₀ ⟨u, hu⟩).symm
  let N_u : Set V := {v : V | G₁.Adj u v}
  have hNu_fin : N_u.Finite := (Set.toFinite V(G₁)).subset fun _ h ↦ h.right_mem
  have hNu_le : N_u.ncard ≤ maxNeighborDegree G := by
    rw [← neighborDegree_def]
    exact (neighborDegree_le_maxNeighborDegree G₁ hu).trans hΔ₁
  let N_i₁ : Set V := {v : V | ∃ e, G₁.IsLink e u v ∧ c₀ e = i₁}
  have hNi₁_sub : N_i₁ ⊆ N_u := fun _ ⟨e, h, _⟩ ↦ h.adj
  have hNi₁_fin : N_i₁.Finite := hNu_fin.subset hNi₁_sub
  have hNi₁_ge3 : 3 ≤ N_i₁.ncard := by
    let E_i₁ : Set (Sym2 V × ℕ) := {e ∈ G₁.incidenceSet u | c₀ e = i₁}
    let f : Sym2 V × ℕ → V := fun e ↦ if h : G₁.Inc e u then h.other else u
    have hmaps : ∀ e ∈ E_i₁, f e ∈ N_i₁ := by
      intro e ⟨he_inc, he_col⟩
      have he_inc' : G₁.Inc e u := (G₁.mem_incidenceSet u e).1 he_inc
      simp only [f, dite_eq_left he_inc']
      exact ⟨e, he_inc'.isLink_other, he_col⟩
    have hinj : Set.InjOn f E_i₁ := by
      intro e₁ ⟨he₁_inc, he₁_col⟩ e₂ ⟨he₂_inc, he₂_col⟩ heq
      have he₁' : G₁.Inc e₁ u := (G₁.mem_incidenceSet u e₁).1 he₁_inc
      have he₂' : G₁.Inc e₂ u := (G₁.mem_incidenceSet u e₂).1 he₂_inc
      simp only [f, dite_eq_left he₁', dite_eq_left he₂'] at heq
      exact huniq₁ e₁ e₂ u he₁'.other he₁'.isLink_other (heq ▸ he₂'.isLink_other)
        (he₁_col.trans he₂_col.symm)
    have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj hNi₁_fin
    rw [← colorDegree_def] at hle
    omega
  have hex_cont : ∀ j ∈ C_set, ∃ e ∈ E(G₁), G₁.Inc e u ∧ c₀ e = j ∧
      IsContributingEdge G₁ c₀ w₀ e :=
    fun j hj ↦ exists_isContributingEdge_of_feasible G₁ hghz₁ hj hu
  let edgeOf : ℕ → Sym2 V × ℕ := fun j ↦
    if hj : j ∈ C_set then Classical.choose (hex_cont j hj) else (Sym2.diag u, 0)
  have hedgeOf_spec : ∀ j : ℕ, ∀ hj : j ∈ C_set,
      edgeOf j ∈ E(G₁) ∧ G₁.Inc (edgeOf j) u ∧ c₀ (edgeOf j) = j ∧
        IsContributingEdge G₁ c₀ w₀ (edgeOf j) := by
    intro j hj
    simp only [edgeOf, dite_eq_left hj]
    exact Classical.choose_spec (hex_cont j hj)
  let nbrOf : ℕ → V := fun j ↦
    if hj : j ∈ C_set then (hedgeOf_spec j hj).2.1.other else u
  have hnbrOf_link : ∀ j : ℕ, ∀ hj : j ∈ C_set, G₁.IsLink (edgeOf j) u (nbrOf j) := by
    intro j hj
    simp only [nbrOf, dite_eq_left hj]
    exact (hedgeOf_spec j hj).2.1.isLink_other
  have hnbrOf_col : ∀ j : ℕ, ∀ hj : j ∈ C_set, c₀ (edgeOf j) = j :=
    fun j hj ↦ (hedgeOf_spec j hj).2.2.1
  have hnbrOf_cont : ∀ j : ℕ, ∀ hj : j ∈ C_set, IsContributingEdge G₁ c₀ w₀ (edgeOf j) :=
    fun j hj ↦ (hedgeOf_spec j hj).2.2.2
  let C_rem : Set ℕ := C_set \ {i₁}
  let N_other : Set V := nbrOf '' C_rem
  have hNother_sub : N_other ⊆ N_u := by
    rintro v ⟨j, hj, rfl⟩
    exact (hnbrOf_link j hj.1).adj
  have hNother_fin : N_other.Finite := hNu_fin.subset hNother_sub
  have hinj_nbr : Set.InjOn nbrOf C_rem := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hc_ne : c₀ (edgeOf j₁) ≠ c₀ (edgeOf j₂) := by
      rw [hnbrOf_col j₁ hj₁.1, hnbrOf_col j₂ hj₂.1]
      exact hne
    have hnot := (not_isContributingEdge_of_parallel_diff_color G₁ (by rw [hV₁]; omega)
      hghz₁ huniq₁ (hnbrOf_link j₁ hj₁.1) (heq ▸ hnbrOf_link j₂ hj₂.1) hc_ne).1
    exact hnot (hnbrOf_cont j₁ hj₁.1)
  have hCrem_le : C_rem.ncard ≤ N_other.ncard :=
    Set.ncard_le_ncard_of_injOn nbrOf (fun j hj ↦ ⟨j, hj, rfl⟩) hinj_nbr hNother_fin
  have hCrem_eq : C_rem.ncard = C_set.ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hi₁_mem
  have hdisj : Disjoint N_i₁ N_other := by
    refine Set.disjoint_left.2 fun v ⟨e₁, hlink₁, hce₁⟩ ⟨j, hj, hvj⟩ ↦ ?_
    have hc_ne : c₀ e₁ ≠ c₀ (edgeOf j) := by
      rw [hce₁, hnbrOf_col j hj.1]
      exact fun h ↦ hj.2 h.symm
    have hnot := (not_isContributingEdge_of_parallel_diff_color G₁ (by rw [hV₁]; omega)
      hghz₁ huniq₁ hlink₁ (hvj ▸ hnbrOf_link j hj.1) hc_ne).2
    exact hnot (hnbrOf_cont j hj.1)
  have hunion_le : (N_i₁ ∪ N_other).ncard ≤ N_u.ncard :=
    Set.ncard_le_ncard (Set.union_subset hNi₁_sub hNother_sub) hNu_fin
  rw [Set.ncard_union_eq hdisj hNi₁_fin hNother_fin] at hunion_le
  omega

/-- Lemma (`maximum_degree_3`): for every finite loopless multigraph `G` with `4 < V(G).ncard`,
if `maxNeighborDegree G ≤ 3`, then `G.matchingIndex ≤ 2`. -/
theorem maximum_degree_3 (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) (hΔ : maxNeighborDegree G ≤ 3) :
    G.matchingIndex ≤ 2 := by
  by_contra! hgt
  have hle := three_add_sub_one_le_maxNeighborDegree G hV le_rfl hgt
  omega

/-- Lemma (`max_deg_atleast_four`): for every finite loopless multigraph `G` with
`4 < V(G).ncard`, if `4 ≤ maxNeighborDegree G`, then
`G.matchingIndex ≤ maxNeighborDegree G - 2`. -/
theorem max_deg_atleast_four (G : Graph V E) [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) (hΔ : 4 ≤ maxNeighborDegree G) :
    G.matchingIndex ≤ maxNeighborDegree G - 2 := by
  by_contra! hgt
  have hk3 : 3 ≤ maxNeighborDegree G - 1 := by omega
  have hk : maxNeighborDegree G - 1 ≤ G.matchingIndex := by omega
  have hle := three_add_sub_one_le_maxNeighborDegree G hV hk3 hk
  omega

/-- Theorem (`thm:max_degree`): for every finite loopless multigraph `G` with `4 < V(G).ncard`:
- if `maxNeighborDegree G ≤ 3`, then `G.matchingIndex ≤ 2 ≤ V(G).ncard - 3`;
- if `4 ≤ maxNeighborDegree G`, then
  `G.matchingIndex ≤ maxNeighborDegree G - 2 ≤ V(G).ncard - 3`. -/
theorem thm_max_degree (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) :
    (maxNeighborDegree G ≤ 3 → G.matchingIndex ≤ 2 ∧ 2 ≤ V(G).ncard - 3) ∧
    (4 ≤ maxNeighborDegree G →
      G.matchingIndex ≤ maxNeighborDegree G - 2 ∧ maxNeighborDegree G - 2 ≤ V(G).ncard - 3) := by
  refine ⟨fun hΔ ↦ ⟨maximum_degree_3 G hV hΔ, by omega⟩, fun hΔ ↦ ?_⟩
  have hle := maxNeighborDegree_le_ncard_sub_one G
  exact ⟨max_deg_atleast_four G hV hΔ, by omega⟩

/-- Corollary of `thm:max_degree`: for every finite loopless multigraph `G` with
`4 < V(G).ncard`, `G.matchingIndex ≤ V(G).ncard - 3`. -/
theorem matchingIndex_le_ncard_sub_three (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hV : 4 < V(G).ncard) :
    G.matchingIndex ≤ V(G).ncard - 3 := by
  by_cases hΔ : maxNeighborDegree G ≤ 3
  · have h := (thm_max_degree G hV).1 hΔ
    exact h.1.trans h.2
  · have h := (thm_max_degree G hV).2 (by omega)
    exact h.1.trans h.2

end MaxDegreeBounds

end Papers.arxiv_2610_22190
