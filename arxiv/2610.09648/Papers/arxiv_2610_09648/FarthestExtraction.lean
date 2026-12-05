module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09648.ExtractionSetup
import Mathlib.Tactic.Zify

/-!
# Farthest-Vertex Extraction (`arXiv:2610.09648`)

Proves Lemma 5.1 (`\label{lem:farthest-extraction}`, `lem_farthest_extraction`) from Section 5 of
Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng, *"An asymptotically tight bound on oriented diameter"*
(`arXiv:2610.09648`), under standard Lean axioms.

Given a `CoreState G p` whose saving `δ` lies in the deficit range `δ + 9 ≤ r + t`, descends
from `J_ℓ` (`ℓ = r + ε - 2`) to `s = ⌊δ / 2⌋ + 2`, chooses a real vertex `w ∈ U` at depth `s - 1`,
proves by upward induction that every real path from `w` to a positive attachment at eccentricity
`R` has length at least `2R - s`, verifies `G.dist p w = radNat G`, and constructs a `ξ`–`w`
geodesic of length `ℓ` with all internal vertices in `U`.

## Main declarations

* `lem_farthest_extraction`: Lemma 5.1, producing `ξ`, `w`, `U`, `Q_ξw`, real `ξ`-tree paths, and
  the `2ℓ - K` internal lower bound ready for `rebuiltAlignedTrees` and `rebuilt_core`.

## Source correspondence

* `new.tex`, Section 5, Lemma 5.1 (`\label{lem:farthest-extraction}`,
  lines 442–471).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648

open Set
open scoped Graph Sym2 ArmedRootedGraph

section ExtractionHelpers

private structure ExtCase1Chain {α β : Type*} (J J' : ArmedRootedGraph α β) : Prop
    extends Case1Chain J J' where
  ordVerts_of_mem : ∀ v ∈ J.ordVerts, v ∈ V(J'.graph) → v ∈ J'.ordVerts

private lemma ExtCase1Chain.refl {α β : Type*} (J : ArmedRootedGraph α β) :
    ExtCase1Chain J J where
  toCase1Chain := Case1Chain.refl J
  ordVerts_of_mem _ hv _ := hv

private lemma ExtCase1Chain.trans {α β : Type*} {J₁ J₂ J₃ : ArmedRootedGraph α β}
    (h₁₂ : ExtCase1Chain J₁ J₂) (h₂₃ : ExtCase1Chain J₂ J₃) : ExtCase1Chain J₁ J₃ where
  toCase1Chain := h₁₂.toCase1Chain.trans h₂₃.toCase1Chain
  ordVerts_of_mem v hv₁ hv₃ :=
    h₂₃.ordVerts_of_mem v (h₁₂.ordVerts_of_mem v hv₁ (h₂₃.le.vertexSet_mono hv₃)) hv₃

private lemma case1_candMinLen_le {α β : Type*} (isH : Bool) (J : ArmedRootedGraph α β)
    (hne : (rootNeighbors J).Nonempty) (hdisc : ¬ (J.graph.deleteVerts {J.root}).Connected)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root}))
    {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ} (huK : u ∈ V(K))
    (huC : u ∈ (case1Child J hK).ordVerts) :
    candMinLen J (rootedOrient isH J) R 0 u ≤
      candMinLen (case1Child J hK) (rootedOrient isH (case1Child J hK)) R 0 u := by
  have heccK : (case1Child J hK).graph.ecc (case1Child J hK).root ≤ R := by
    rw [case1Child_root]; exact (case1Child_ecc_le J hK).trans hR
  obtain ⟨qC, hqC_c, _⟩ := (rootedOrient_spec isH (case1Child J hK) heccK huC).2
  obtain ⟨q₀, hq₀_c, hq₀_len⟩ := exists_candValid_length_eq_candMinLen ⟨qC, hqC_c⟩
  have hrest : (rootedOrient isH J).restrict (case1Child_le J hK) =
      rootedOrient isH (case1Child J hK) := by
    rw [rootedOrient_case1 isH J hne hdisc]; exact case1_glueOrientation_restrict ..
  have hqJ := case1_candValid_mapLe J hK hrest huK hq₀_c
  simpa [hq₀_len] using candMinLen_le hqJ

private lemma case1Child_ext_chain {α β : Type*} (J : ArmedRootedGraph α β)
    {K : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hK : K.IsConnectedComponentOf (J.graph.deleteVerts {J.root})) :
    ExtCase1Chain J (case1Child J hK) where
  le := case1Child_le J hK
  root_eq := case1Child_root J hK
  ordVerts_sub := (case1Child_ordVerts J hK) ▸ inter_subset_left
  armTargets_sub := (case1Child_armTargets J hK) ▸ inter_subset_left
  mem_armTargets_of_mem s hs hsV := by
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at hsV
    rw [case1Child_armTargets]
    exact ⟨hs, hsV.resolve_left (J.armTargets_subset hs).2⟩
  dist_eq v hv := by rw [case1Child_root]; exact case1Child_dist J hK hv
  lift_avoiding_root {a b} w ha hanr hroot := by
    classical
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at ha
    have haK : a ∈ V(K) := ha.resolve_left hanr
    have hwK : ∀ z ∈ w.support, z ∈ V(K) := fun z hz ↦ by
      have hwD : ∀ u ∈ w.support, u ∉ ({J.root} : Set (α ⊕ ℕ)) :=
        fun u hu h0 ↦ hroot u hu (mem_singleton_iff.mp h0)
      have haD : a ∈ V(J.graph.deleteVerts {J.root}) := by
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
        exact ⟨w.support_subset_vertexSet ((case1Child_le J hK).vertexSet_mono
          (by rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ haK))
          a w.start_mem_support, hanr⟩
      have htake : (J.graph.deleteVerts {J.root}).Walk a z :=
        (w.takeUntil z hz).transfer Graph.deleteVerts_le fun f hf ↦ by
          obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hf
          have hx : x ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append])
          have hy : y ∈ w.support := w.support_takeUntil_subset_support hz
            (hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons])
          exact ((J.graph.deleteVerts_isLink {J.root}).mpr ⟨hxy, hwD x hx, hwD y hy⟩).edge_mem
      exact hK.isClosedSubgraph.mem_vertexSet_of_reachable haK (htake.reachable haD)
    refine ⟨fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [case1Child_graph, case1Graph_vertexSet]; exact mem_insert_of_mem _ (hwK z hz)
    · obtain ⟨x, y, hxy, p₁, p₂, hdp⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he
      have hx : x ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append]
      have hy : y ∈ w.support := hdp ▸ by simp [Graph.Walk.support_append, Graph.Walk.support_cons]
      rw [case1Child_graph]
      exact ((case1Graph_isLink J K).mpr
        ⟨hxy, mem_insert_of_mem _ (hwK x hx), mem_insert_of_mem _ (hwK y hy)⟩).edge_mem
  ordVerts_of_mem v hv hvV := by
    rw [case1Child_graph, case1Graph_vertexSet, mem_insert_iff] at hvV
    rw [case1Child_ordVerts]
    exact ⟨hv, hvV.resolve_left ((mem_ordVerts_iff J).mp hv).2.1⟩

private lemma candValid_isZeroReturn_subU_true {α β : Type*} (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (ho : isOtherRedComp J U) {R : ℕ} (hR : J.graph.ecc J.root ≤ R) {u : α ⊕ ℕ}
    (huU : u ∈ V(U)) :
    let JC := subUChild J hconn htwo hU true
    candMinLen J (rootedOrient true J) R 0 u ≤
      candMinLen JC (rootedOrient true JC) (R - 1) 0 u + 2 * R := by
  classical
  dsimp only
  let JC := subUChild J hconn htwo hU true
  have huJC : u ∈ JC.ordVerts := (subUChild_ordVerts J hconn htwo hU true) ▸ Or.inl huU
  have heccC : JC.graph.ecc JC.root ≤ R - 1 := by
    have := subUChild_ecc_add_one_le J hconn htwo hU true; dsimp only [JC]; omega
  obtain ⟨q₀, hq₀_c, _⟩ := (rootedOrient_spec true JC heccC huJC).2
  obtain ⟨qU, hqU_c, hqU_len⟩ := exists_candValid_length_eq_candMinLen ⟨q₀, hq₀_c⟩
  have hnb : ¬ isBlueComp J U := fun hb ↦ isOtherRedComp_not_isBlueComp J hU ho hb
  have hrule : subU_ruleFor true J U = true := (subU_ruleFor_true_iff true J U).mpr ⟨rfl, ho⟩
  have hagree : ∀ {e : β ⊕ ℕ}, e ∈ subURetainedEdges J U →
      ∀ (heJ : e ∈ E(J.graph)) (heC : e ∈ E(JC.graph)) {a b : α ⊕ ℕ}, J.graph.IsLink e a b →
      (((rootedOrient true JC).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
       ((rootedOrient true JC).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
      (((rootedOrient true J).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
       ((rootedOrient true J).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) := fun {e} he heJ heC {a b} hl h ↦ by
    rw [← subU_compOrient_of_not_blue J (rootedOrient true JC) hnb] at h
    rw [rootedOrient_case3 true J hconn htwo]
    have heC' : e ∈ E((subUChild J hconn htwo hU (subU_ruleFor true J U)).graph) := by
      rw [hrule]; exact heC
    have h_transport : ∀ (r₁ r₂ : Bool), r₁ = r₂ →
        ∀ (he₁ : e ∈ E((subUChild J hconn htwo hU r₁).graph))
          (he₂ : e ∈ E((subUChild J hconn htwo hU r₂).graph)),
        (((subU_compOrient J U (rootedOrient true (subUChild J hconn htwo hU r₁))).tail
            ⟨e, he₁⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((subU_compOrient J U (rootedOrient true (subUChild J hconn htwo hU r₁))).head
            ⟨e, he₁⟩ : α ⊕ ℕ) = mapSubUVert J U b) →
        (((subU_compOrient J U (rootedOrient true (subUChild J hconn htwo hU r₂))).tail
            ⟨e, he₂⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
         ((subU_compOrient J U (rootedOrient true (subUChild J hconn htwo hU r₂))).head
            ⟨e, he₂⟩ : α ⊕ ℕ) = mapSubUVert J U b) := by
      rintro r₁ r₂ rfl _ _ h0; exact h0
    exact (subU_glueOrientation_agrees_comp J hconn htwo (subU_ruleFor true J)
      (subA_orient J) _ hU he heJ heC' hl).mpr
      (h_transport true (subU_ruleFor true J U) hrule.symm heC heC' h)
  have hrestA : (rootedOrient true J).restrict (subA_le J) = subA_orient J := by
    rw [rootedOrient_case3 true J hconn htwo]; exact subU_glueOrientation_restrict_subA ..
  obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J U).mp ho
  obtain ⟨s, hsA, rJ, hrJ_fo, hrJ_ord, hrJ_le⟩ : ∃ s ∈ subUAtts J U, ∃ rJ : J.graph.Walk u s,
      rJ.FollowsOrientation (rootedOrient true J) ∧ (∀ z ∈ rJ.support, z ∈ J.ordVerts) ∧
      rJ.length ≤ qU.length := by
    rcases subU_restore_candValid J hconn htwo hU true (rootedOrient true J)
        (rootedOrient true JC) hagree huU hqU_c with
      ⟨s, hs0, rJ, -, hfo, hord, hl⟩ | ⟨s, hsP, rJ, -, hfo, hord, hl, -⟩
    · exact ⟨s, subUZeroAtts_mem_att hs0, rJ, hfo, hord, hl.le⟩
    · exact ⟨s, subUPosAtts_mem_att hsP, rJ, hfo, hord, by omega⟩
  have hs_subA := subUAtts_mem_subA hsA
  have hs_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hsA)
  have hs_ntar : s ∉ J.armTargets := fun htar ↦ main_not_otherRed_step J
    ((isMainArmLabel_def J _).mpr ⟨s, htar, (branchRoot_armTarget J htar).symm⟩)
    (hall s (Or.inr hsA) ▸ hv₀)
  obtain ⟨e₀, y₀, h₀, rA, hpr, hy₀, -, -, hrA_ord⟩ :=
    subAFixedReturn_ordRootEdge_ordVerts J hs_subA hs_ord hs_ntar
  obtain ⟨h₀J, w, -, hwp, hwfo, hwlen, hword⟩ := subUChild_glue_zero_return J hrestA rJ hrJ_fo
    hrJ_ord h₀ rA (hpr ▸ subAFixedReturn_followsOrientation J hs_subA) hrA_ord
  have hzero : IsZeroReturn J (rootedOrient true J) (w.append h₀J.toWalk) :=
    (isZeroReturn_def J (rootedOrient true J) _).mpr ⟨hwp, hwfo, e₀, y₀, h₀J, w, rfl, hy₀, hword⟩
  have hR_all : ∀ x ∈ V(J.graph), J.graph.dist J.root x ≤ R := fun x hx ↦
    (J.connected.dist_le_ecc J.root_mem hx).trans hR
  have hu_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU)
  have hR1 : 1 ≤ R := (ord_pos_dist_step hu_ord).trans (hR_all u (J.ordVerts_subset hu_ord))
  have hs1 : 1 ≤ J.graph.dist J.root s := ord_pos_dist_step hs_ord
  have hA_len := (subAFixedReturn_length_le J hs_subA hR_all).2.2.1
    ((mem_ordVerts_iff J).mp hs_ord).2.1
  have hpr_len := congrArg Graph.Walk.length hpr
  have hq_cand : CandValid J (rootedOrient true J) R 0 u (w.append h₀J.toWalk) :=
    isZeroReturn_candValid_step J hzero
  have hle := candMinLen_le hq_cand
  dsimp only [JC] at hqU_len ⊢
  omega

private lemma otherRed_step_with_min {α β : Type*} (J : ArmedRootedGraph α β)
    {R δ : ℕ} (hR : J.graph.ecc J.root ≤ R) (hR2 : 2 ≤ R)
    (hF_lt : boundF R < boundA R - δ) (hAp_lt : boundA (R - 1) < boundA R - δ)
    (h2R_lt : 2 * R < boundA R - δ) {u : α ⊕ ℕ} (hu : u ∈ J.ordVerts)
    (hmin : boundA R - δ ≤ candMinLen J (rootedOrient true J) R 0 u) :
    ∃ (J' : ArmedRootedGraph α β) (_ : ExtCase1Chain J J')
      (hconn' : (J'.graph.deleteVerts {J'.root}).Connected)
      (htwo' : ∃ v₁ ∈ rootNeighbors J', ∃ v₂ ∈ rootNeighbors J', v₁ ≠ v₂)
      (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J'.graph.deleteVerts V(subA J'))),
      J'.graph.ecc J'.root = R ∧ u ∈ J'.ordVerts ∧ u ∈ V(U) ∧ isOtherRedComp J' U ∧
      boundA R - δ ≤ candMinLen J' (rootedOrient true J') R 0 u ∧
      let JC := subUChild J' hconn' htwo' hU true
      JC.graph.ecc JC.root ≤ R - 1 ∧
      boundA R - δ - 2 * R ≤ candMinLen JC (rootedOrient true JC) (R - 1) 0 u := by
  induction J using rooted_measure_induction generalizing u with
  | h J ih =>
    have hlt_ecc : ¬ J.graph.ecc J.root < R := fun hlt ↦ by
      obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true J le_rfl hu
      have hz_ecc := J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)
      have hq_A := (hq_C.trans (boundC_le_boundA hz_ecc)).trans (boundA_mono (by omega :
        J.graph.ecc J.root ≤ R - 1))
      have hle := candMinLen_le (candValid_mono (le_of_lt hlt) le_rfl hq)
      omega
    have hecc_eq : J.graph.ecc J.root = R := le_antisymm hR (Nat.le_of_not_lt hlt_ecc)
    have hne := exists_rootNeighbor_ord_step hu
    by_cases hconn : (J.graph.deleteVerts {J.root}).Connected
    · rcases unique_or_two_rootNeighbors J hne with ⟨v, hv, huniq⟩ | htwo
      · exfalso
        obtain ⟨-, ⟨q, hq, hq_I, -⟩⟩ := rootedOrient_case2_extra true J hconn hv huniq hR hu
        have hIF := hq_I.trans (boundI_le_boundF (ord_pos_dist_step hu)
          ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
        have hle := candMinLen_le hq
        omega
      · have huA : u ∉ V(subA J) := fun huA ↦ by
          obtain ⟨-, ⟨q, hq, hq_C, hq_I, -⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hu
          have hle := candMinLen_le hq
          by_cases hz2 : 2 ≤ J.graph.dist J.root u
          · have hIF := (hq_I (Or.inr (Or.inr ⟨huA, hz2⟩))).trans
              (boundI_le_boundF (ord_pos_dist_step hu)
                ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            omega
          · have hz1 : J.graph.dist J.root u = 1 := by
              have := ord_pos_dist_step hu; omega
            rw [hz1, boundC_one] at hq_C
            omega
        have huD : u ∈ V(J.graph.deleteVerts V(subA J)) := by
          simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, huA]
        obtain ⟨U, hU, huU⟩ : ∃ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
            (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))), u ∈ V(U) :=
          ⟨_, ((J.graph.deleteVerts V(subA J)).connectedComponentOf u huD).2,
            Graph.mem_vertexSet_connectedComponentOf_self huD⟩
        have ho_U : isOtherRedComp J U := by
          rcases subU_comp_color_cases J hconn htwo hU with hm | ho | hb
          · exfalso
            obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hu
            have hpos := (isRedLabel_iff_of_ordVert_hasPosGeodesic J hu).mp (hm u (Or.inl huU))
            have hIF := (hq_I (Or.inl hpos)).trans (boundI_le_boundF (ord_pos_dist_step hu)
              ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            have hle := candMinLen_le hq
            omega
          · exact ho
          · exfalso
            obtain ⟨-, ⟨q, hq, -, hq_I, -⟩⟩ := rootedOrient_case3_extra true J hconn htwo hR hu
            have hIF := (hq_I (Or.inr (Or.inl ((isBlueComp_def J U).mp hb u (Or.inl huU)).1))).trans
              (boundI_le_boundF (ord_pos_dist_step hu)
                ((J.connected.dist_le_ecc J.root_mem (J.ordVerts_subset hu)).trans hR))
            have hle := candMinLen_le hq
            omega
        have hstep : boundA R - δ - 2 * R ≤ candMinLen (subUChild J hconn htwo hU true)
            (rootedOrient true (subUChild J hconn htwo hU true)) (R - 1) 0 u :=
          Nat.sub_le_of_le_add (hmin.trans (candValid_isZeroReturn_subU_true J hconn htwo hU ho_U
            hR huU))
        have heccC : (subUChild J hconn htwo hU true).graph.ecc
            (subUChild J hconn htwo hU true).root ≤ R - 1 := by
          have := subUChild_ecc_add_one_le J hconn htwo hU true; omega
        exact ⟨J, ExtCase1Chain.refl J, hconn, htwo, U, hU, hecc_eq, hu, huU, ho_U, hmin,
          heccC, hstep⟩
    · have huD : u ∈ V(J.graph.deleteVerts {J.root}) := by
        simp [Graph.vertexSet_deleteVerts, J.ordVerts_subset hu, ((mem_ordVerts_iff J).mp hu).2.1]
      let Comp := (J.graph.deleteVerts {J.root}).connectedComponentOf u huD
      have huK := Graph.mem_vertexSet_connectedComponentOf_self huD
      have huC : u ∈ (case1Child J Comp.2).ordVerts :=
        (case1Child_ordVerts J Comp.2) ▸ ⟨hu, huK⟩
      have heccK : (case1Child J Comp.2).graph.ecc (case1Child J Comp.2).root ≤ R := by
        rw [case1Child_root]; exact (case1Child_ecc_le J Comp.2).trans hR
      have hminC := case1_candMinLen_le true J hne hconn Comp.2 hR huK huC
      obtain ⟨J', hC', hconn', htwo', U, hU, hecc', hu', huU, ho, hmin', heccC, hstep'⟩ :=
        ih (case1Child J Comp.2) (case1Child_rootedMeasure_lt J hconn Comp.2) heccK huC
          (hmin.trans hminC)
      exact ⟨J', (case1Child_ext_chain J Comp.2).trans hC', hconn', htwo', U, hU, hecc', hu',
        huU, ho, hmin', heccC, hstep'⟩

private lemma walk_first_exit_subU {α β : Type*} (J : ArmedRootedGraph α β)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {a b : α ⊕ ℕ} (ha : a ∈ V(U)) (hb : b ∈ V(subA J)) (W : J.graph.Walk a b)
    (hW_p : W.IsPath) (hW_ord : ∀ z ∈ W.support, z ∈ J.ordVerts) :
    ∃ (z : α ⊕ ℕ) (W₁ : J.graph.Walk a z) (W₂ : J.graph.Walk z b),
      z ∈ subUAtts J U ∧ W₁.IsPath ∧ W₂.IsPath ∧ W₁.length + W₂.length = W.length ∧
      W₁.support ⊆ W.support ∧ (∀ u ∈ W₁.support, u ∈ V(U) ∨ u = z) ∧
      (∀ e ∈ W₁.edges, e ∈ subURetainedEdges J U) ∧
      (∀ u ∈ W₂.support, u ∈ J.ordVerts) := by
  induction W with
  | nil => exact (notMem_subA_of_mem_subU hU ha hb).elim
  | @cons a c b e hl q ih =>
    rw [Graph.Walk.isPath_cons] at hW_p
    have hc_ord : c ∈ J.ordVerts := hW_ord c (by simp [q.start_mem_support])
    by_cases hcA : c ∈ V(subA J)
    · have hz_att : c ∈ subUAtts J U := (mem_subUAtts_iff).mpr ⟨hcA, a, ha, hl.adj⟩
      refine ⟨c, hl.toWalk, q, hz_att, (Graph.IsLink.isPath_toWalk_iff hl).mpr hl.ne,
        hW_p.1, by simp [Nat.add_comm], fun u hu ↦ ?_, fun u hu ↦ ?_, fun f hf ↦ ?_,
        fun u hu ↦ hW_ord u (by simp [hu])⟩
      · rw [Graph.IsLink.support_toWalk] at hu
        simp only [Graph.Walk.support_cons, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        exact hu.elim Or.inl (fun h ↦ Or.inr (h ▸ q.start_mem_support))
      · rw [Graph.IsLink.support_toWalk] at hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        exact hu.elim (fun h ↦ Or.inl (h ▸ ha)) Or.inr
      · rw [Graph.IsLink.edges_toWalk, List.mem_singleton] at hf
        exact hf ▸ mem_subURetainedEdges_iff.mpr ⟨hl.edge_mem, a, ha, c, hl⟩
    · have hlD : (J.graph.deleteVerts V(subA J)).IsLink e a c := by
        rw [Graph.deleteVerts_isLink]
        exact ⟨hl, notMem_subA_of_mem_subU hU ha, hcA⟩
      have hcU : c ∈ V(U) :=
        ((hU.le.isLink_iff (hU.isClosedSubgraph.closed hlD.inc_left ha)).mpr hlD).right_mem
      obtain ⟨z, W₁, W₂, hz_att, hW₁_p, hW₂_p, hlen, hsub, hsup, hed, hord2⟩ :=
        ih hcU hb hW_p.1 (fun u hu ↦ hW_ord u (by simp [hu]))
      refine ⟨z, .cons e hl W₁, W₂, hz_att,
        (Graph.Walk.isPath_cons e hl W₁).mpr ⟨hW₁_p, fun hm ↦ hW_p.2 (hsub hm)⟩, hW₂_p,
        by simp [Graph.Walk.length_cons]; omega, fun u hu ↦ ?_, fun u hu ↦ ?_, fun f hf ↦ ?_,
        hord2⟩
      · rw [Graph.Walk.support_cons, List.mem_cons] at hu ⊢
        exact hu.imp id (fun h ↦ hsub h)
      · rw [Graph.Walk.support_cons, List.mem_cons] at hu
        exact hu.elim (fun h ↦ Or.inl (h ▸ ha)) (hsup u)
      · rw [Graph.Walk.edges_cons, List.mem_cons] at hf
        exact hf.elim (fun h ↦ h ▸ mem_subURetainedEdges_iff.mpr ⟨hl.edge_mem, a, ha, c, hl⟩)
          (hed f)

private lemma two_le_walk_otherRed_to_mainArm {α β : Type*} (J : ArmedRootedGraph α β)
    {z e : α ⊕ ℕ} (ho : isOtherRedLabel J (branchRoot J z)) (he : e ∈ J.armTargets)
    (W : J.graph.Walk z e) (hW_ord : ∀ u ∈ W.support, u ∈ J.ordVerts) : 2 ≤ W.length := by
  have hz_ord : z ∈ J.ordVerts := hW_ord z W.start_mem_support
  have he_ord : e ∈ J.ordVerts := J.armTargets_subset_ordVerts he
  have hm : isMainArmLabel J (branchRoot J e) :=
    (isMainArmLabel_def J _).mpr ⟨e, he, (branchRoot_armTarget J he).symm⟩
  cases hW : W with
  | nil => exact (main_not_otherRed_step J hm ho).elim
  | @cons _ w _ f hl q =>
    cases hq : q with
    | nil =>
      have hne_br : branchRoot J z ≠ branchRoot J e := fun heq ↦
        main_not_otherRed_step J hm (heq ▸ ho)
      have hadj_br : labelAdj J (branchRoot J z) (branchRoot J e) := (labelAdj_def J _ _).mpr
        ⟨branchRoot_mem_rootNeighbors J (J.ordVerts_subset hz_ord)
            ((mem_ordVerts_iff J).mp hz_ord).2.1,
          branchRoot_mem_rootNeighbors J (J.ordVerts_subset he_ord)
            ((mem_ordVerts_iff J).mp he_ord).2.1,
          hne_br, z, ⟨J.ordVerts_subset hz_ord, ((mem_ordVerts_iff J).mp hz_ord).2.1⟩,
          e, ⟨J.ordVerts_subset he_ord, ((mem_ordVerts_iff J).mp he_ord).2.1⟩, rfl, rfl, hl.adj⟩
      exact (isOtherRedLabel_not_adj_mainArm J ho hm hadj_br).elim
    | cons _ _ _ => simp [Graph.Walk.length_cons]

private lemma subUChild_true_ecc_eq_of_le {α β : Type*} (JC : ArmedRootedGraph α β)
    {R' δ : ℕ} (hecc_le : JC.graph.ecc JC.root ≤ R')
    (hAp : boundA (R' - 1) < boundA R' - δ) {u : α ⊕ ℕ} (hu : u ∈ JC.ordVerts)
    (hmin : boundA R' - δ ≤ candMinLen JC (rootedOrient true JC) R' 0 u) :
    JC.graph.ecc JC.root = R' := by
  by_contra hne
  have hlt : JC.graph.ecc JC.root ≤ R' - 1 := by omega
  obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true JC le_rfl hu
  have hz := JC.connected.dist_le_ecc JC.root_mem (JC.ordVerts_subset hu)
  have hq_A := (hq_C.trans (boundC_le_boundA hz)).trans (boundA_mono hlt)
  have hle := candMinLen_le (candValid_mono hecc_le le_rfl hq)
  omega

private lemma subUChild_true_dist_root_le_one {α β : Type*} (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {s : α ⊕ ℕ} (hs : s ∈ subUPosAtts J U) :
    (subUChild J hconn htwo hU true).graph.dist (subUChild J hconn htwo hU true).root s ≤ 1 := by
  let JC := subUChild J hconn htwo hU true
  have hsC : s ∈ JC.armTargets := (subUChild_armTargets J hconn htwo hU true) ▸ hs
  have hlen : (JC.mainArm s hsC).length = 1 := by
    have h1 := (subUChild_armLength J hconn htwo hU true hsC).1
    rw [subUArmLen_true] at h1; exact h1
  exact (Graph.Walk.dist_le (JC.mainArm s hsC) JC.root_mem).trans_eq hlen

private lemma subUChild_true_ordVerts_sub_U {V : Type*} {G : SimpleGraph V} {p : V} {δ : ℕ}
    (E : ExtractionBranchInit G p δ) {J_R' : ArmedRootedGraph V (Sym2 V)}
    (hC' : Case1Chain E.childEll J_R')
    (hconn' : (J_R'.graph.deleteVerts {J_R'.root}).Connected)
    (htwo' : ∃ v₁ ∈ rootNeighbors J_R', ∃ v₂ ∈ rootNeighbors J_R', v₁ ≠ v₂)
    {V_comp : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)}
    (hV : V_comp.IsConnectedComponentOf (J_R'.graph.deleteVerts V(subA J_R')))
    (hoV : isOtherRedComp J_R' V_comp) :
    (subUChild J_R' hconn' htwo' hV true).ordVerts ⊆ V(E.U') := by
  intro z hz
  rw [subUChild_ordVerts] at hz
  have hz_ord' : z ∈ J_R'.ordVerts := mem_subU_subset_ordVerts J_R' hconn' htwo' hV
    (hz.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h))
  have hz_not_tar' : z ∉ J_R'.armTargets := fun htar ↦ by
    rcases hz with hzV | hzP
    · exact notMem_subA_of_mem_subU hV hzV (armTargets_subset_subA J_R' htar)
    · obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J_R' V_comp).mp hoV
      exact main_not_otherRed_step J_R'
        ((isMainArmLabel_def J_R' _).mpr ⟨z, htar, (branchRoot_armTarget J_R' htar).symm⟩)
        (hall z (Or.inr (subUPosAtts_mem_att hzP)) ▸ hv₀)
  have hz_ell : z ∈ E.childEll.ordVerts := hC'.ordVerts_sub hz_ord'
  rw [ExtractionBranchInit.childEll_def, subUChild_ordVerts] at hz_ell
  rcases hz_ell with hzU | hzP
  · exact hzU
  · exfalso
    have hz_tar_ell : z ∈ E.childEll.armTargets := by
      rw [ExtractionBranchInit.childEll_def, subUChild_armTargets]; exact hzP
    exact hz_not_tar' (hC'.mem_armTargets_of_mem z hz_tar_ell (J_R'.ordVerts_subset hz_ord'))

private lemma transfer_ordWalk_case1 {α β : Type*} {J J' : ArmedRootedGraph α β}
    (hC : ExtCase1Chain J J') {a b : α ⊕ ℕ} (haV : a ∈ V(J'.graph)) (hb_tar : b ∈ J.armTargets)
    (W : J.graph.Walk a b) (hW_p : W.IsPath) (hW_ord : ∀ z ∈ W.support, z ∈ J.ordVerts) :
    ∃ W' : J'.graph.Walk a b, W'.IsPath ∧ W'.length = W.length ∧ b ∈ J'.armTargets ∧
      ∀ z ∈ W'.support, z ∈ J'.ordVerts := by
  have ha_ord := hW_ord a W.start_mem_support
  have hanr : a ≠ J.root := ((mem_ordVerts_iff J).mp ha_ord).2.1
  have hnr_sup : ∀ z ∈ W.support, z ≠ J.root := fun z hz ↦
    ((mem_ordVerts_iff J).mp (hW_ord z hz)).2.1
  obtain ⟨hWv, hWe⟩ := hC.lift_avoiding_root W haV hanr hnr_sup
  refine ⟨W.transfer hC.le hWe, (W.isPath_transfer hC.le hWe).mpr hW_p,
    W.length_transfer hC.le hWe,
    hC.mem_armTargets_of_mem b hb_tar (hWv b W.end_mem_support), fun z hz ↦ ?_⟩
  rw [Graph.Walk.support_transfer] at hz
  exact hC.ordVerts_of_mem z (hW_ord z hz) (hWv z hz)

private lemma walk_cons_of_length_pos_ext {γ ε : Type*} {H : Graph γ ε} {a b : γ}
    (w : H.Walk a b) (hw : 0 < w.length) :
    ∃ (z₁ : γ) (e : ε) (hl : H.IsLink e a z₁) (q : H.Walk z₁ b), w = .cons e hl q := by
  match w with
  | .nil => simp at hw
  | .cons e hl q => exact ⟨_, e, hl, q, rfl⟩

private lemma walk_from_zeroAtt_to_y' {α β : Type*} {J : ArmedRootedGraph α β}
    {V_comp : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (_hV : V_comp.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (ho : isOtherRedComp J V_comp) {y z : α ⊕ ℕ} (hyV : y ∈ V(V_comp))
    (hy_ord : y ∈ J.ordVerts) (hz0 : z ∈ subUZeroAtts J V_comp) :
    ∃ r_zy : J.graph.Walk z y, r_zy.length = J.graph.dist J.root y - 1 ∧
      J.root ∉ r_zy.support := by
  obtain ⟨v₀, _, hall⟩ := (isOtherRedComp_def J V_comp).mp ho
  have hz_eq : z = v₀ := mem_singleton_iff.mp (subUZeroAtts_redOther_subset J hall hz0)
  have hbr_y : branchRoot J y = z := (hall y (Or.inl hyV)).trans hz_eq.symm
  have hy_mem := J.ordVerts_subset hy_ord
  have hy_nr : y ≠ J.root := ((mem_ordVerts_iff J).mp hy_ord).2.1
  have hpos_len : 0 < (rootedTreeWalk J y hy_mem).length := by
    rw [rootedTreeWalk_length]
    exact (J.connected.reachable J.root_mem hy_mem).pos_dist_of_ne hy_nr.symm
  obtain ⟨z₁, e, hl, q, hw⟩ := walk_cons_of_length_pos_ext _ hpos_len
  have hz₁_eq : z₁ = z := by
    have h1 := branchRoot_apply J hy_mem hy_nr
    rw [hw, walkGetVert_cons_succ, walkGetVert_zero] at h1
    exact h1.symm.trans hbr_y
  have hq_p := ((Graph.Walk.isPath_cons e hl q).mp (hw ▸ rootedTreeWalk_isPath J hy_mem)).1
  have hq_nr := ((Graph.Walk.isPath_cons e hl q).mp (hw ▸ rootedTreeWalk_isPath J hy_mem)).2
  have hq_len : q.length = J.graph.dist J.root y - 1 := by
    have hl1 := rootedTreeWalk_length J hy_mem
    rw [hw, Graph.Walk.length_cons] at hl1; omega
  refine ⟨q.copy hz₁_eq rfl, by rw [Graph.Walk.length_copy, hq_len], ?_⟩
  rw [Graph.Walk.support_copy]; exact hq_nr

private lemma extraction_tower_up {V : Type*} {G : SimpleGraph V} {p : V} {δ : ℕ}
    (E : ExtractionBranchInit G p δ)
    (hK2 : 2 ≤ δ / 2 + 2) (hKℓ : δ / 2 + 2 + 1 ≤ rebuiltBranchLen G.diam)
    (hδ_2K : δ ≤ 2 * (δ / 2 + 2) - 3) :
    ∀ (m R : ℕ), δ / 2 + 2 ≤ R → R ≤ rebuiltBranchLen G.diam →
      R - (δ / 2 + 2) = m →
      ∀ (J_R : ArmedRootedGraph V (Sym2 V)),
      J_R.graph.ecc J_R.root = R →
      Sum.inl E.y ∈ J_R.ordVerts →
      boundA R - δ ≤ candMinLen J_R (rootedOrient true J_R) R 0 (Sum.inl E.y) →
      (R < rebuiltBranchLen G.diam → J_R.ordVerts ⊆ V(E.U')) →
      (R = rebuiltBranchLen G.diam → J_R = E.childEll) →
      ∃ w : V, w ∈ E.realU ∧ Sum.inl w ∈ J_R.ordVerts ∧
        J_R.graph.dist J_R.root (Sum.inl w) = R ∧
        (∀ e ∈ J_R.armTargets, ∀ W : J_R.graph.Walk (Sum.inl w) e, W.IsPath →
          (∀ z ∈ W.support, z ∈ J_R.ordVerts) → 2 * R - (δ / 2 + 2) ≤ W.length) := by
  classical
  let K := δ / 2 + 2
  let ℓ := rebuiltBranchLen G.diam
  intro m
  induction m with
  | zero =>
    intro R hRK hRℓ hm J_R hecc hy hmin hsub _
    have hR_eq : R = K := by omega
    subst hR_eq
    obtain ⟨hF_lt, hAp_lt, h2R_lt, _, _, _⟩ :=
      extraction_step_bounds (s := K) (R := K) (δ := δ) hK2 le_rfl hδ_2K
    obtain ⟨J_K', hC_K, hconn_K, htwo_K, V_K, hV_K, hecc_K', hy_K', hy_VK, ho_VK, _,
        hecc_c_le, hmin_c⟩ :=
      otherRed_step_with_min J_R (le_of_eq hecc) hK2 hF_lt hAp_lt h2R_lt hy hmin
    let J_c := subUChild J_K' hconn_K htwo_K hV_K true
    have hecc_c_eq : J_c.graph.ecc J_c.root = K - 1 := by
      by_contra hne
      have hlt : J_c.graph.ecc J_c.root ≤ K - 2 := by dsimp only [J_c] at hne ⊢; omega
      have hy_c : Sum.inl E.y ∈ J_c.ordVerts :=
        (subUChild_ordVerts J_K' hconn_K htwo_K hV_K true) ▸ Or.inl hy_VK
      obtain ⟨-, ⟨q, hq, hq_C, -⟩⟩ := rootedOrient_spec true J_c le_rfl hy_c
      have hz := J_c.connected.dist_le_ecc J_c.root_mem (J_c.ordVerts_subset hy_c)
      have hq_A := (hq_C.trans (boundC_le_boundA hz)).trans (boundA_mono hlt)
      have hle := candMinLen_le (candValid_mono hecc_c_le le_rfl hq)
      have hA2 := (extraction_step_bounds (s := K) (R := K) (δ := δ) hK2 le_rfl hδ_2K).2.2.2.1
      dsimp only [J_c] at hlt hle hmin_c
      omega
    have : Finite V(J_c.graph) := J_c.finite_verts
    obtain ⟨w₀, hw₀_V, hw₀_dist⟩ := J_c.connected.exists_dist_eq_ecc J_c.root_mem
    have hw₀_nr : w₀ ≠ J_c.root := fun h ↦ by
      rw [h, J_c.graph.dist_self, hecc_c_eq] at hw₀_dist; omega
    have hw₀_not_int : w₀ ∉ J_c.armInteriors := fun hint ↦ by
      obtain ⟨s, hs, hm | hm, hnr, hns⟩ := (mem_armInteriors_iff J_c).mp hint
      · have h2 := arm_len_ge_two_of_interior hm hnr hns
        have h1 := (subUChild_armLength J_K' hconn_K htwo_K hV_K true hs).1
        rw [subUArmLen_true] at h1; dsimp only [J_c] at h2; omega
      · have h2 := arm_len_ge_two_of_interior hm hnr hns
        have h1 := (subUChild_armLength J_K' hconn_K htwo_K hV_K true hs).2
        rw [subUArmLen_true] at h1; dsimp only [J_c] at h2; omega
    have hw₀_ord_c : w₀ ∈ J_c.ordVerts := (mem_ordVerts_iff J_c).mpr ⟨hw₀_V, hw₀_nr, hw₀_not_int⟩
    have hw₀_ord' : w₀ ∈ J_K'.ordVerts :=
      mem_subU_subset_ordVerts J_K' hconn_K htwo_K hV_K <| by
        rw [subUChild_ordVerts] at hw₀_ord_c
        exact hw₀_ord_c.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h)
    have hw₀_ord : w₀ ∈ J_R.ordVerts := hC_K.ordVerts_sub hw₀_ord'
    have hw₀_U' : w₀ ∈ V(E.U') := hsub (by omega) hw₀_ord
    obtain ⟨w, rfl⟩ := E.mem_U_or_att_eq_inl (Or.inl hw₀_U')
    have hw_dist' : J_K'.graph.dist J_K'.root (Sum.inl w) = K := by
      have h1 : J_K'.graph.dist J_K'.root (Sum.inl w) ≤ K :=
        hecc_K' ▸ J_K'.connected.dist_le_ecc J_K'.root_mem (J_K'.ordVerts_subset hw₀_ord')
      have h2 := (subUChild_dist_le J_K' hconn_K htwo_K hV_K true
        ((subUChild_ordVerts J_K' hconn_K htwo_K hV_K true) ▸ hw₀_ord_c)).1
      dsimp only [J_c] at hw₀_dist hecc_c_eq
      omega
    have hw_dist : J_R.graph.dist J_R.root (Sum.inl w) = K :=
      (hC_K.dist_eq (Sum.inl w) (J_K'.ordVerts_subset hw₀_ord')).symm.trans hw_dist'
    refine ⟨w, E.mem_realU_iff.mpr hw₀_U', hw₀_ord, hw_dist, fun e he_tar W hW_p hW_ord ↦ ?_⟩
    obtain ⟨W', hW'_p, hW'_len, he_tar', hW'_ord⟩ :=
      transfer_ordWalk_case1 hC_K (J_K'.ordVerts_subset hw₀_ord') he_tar W hW_p hW_ord
    have hgoal : 2 * K - K ≤ W'.length := by
      rw [show 2 * K - K = K by omega]
      rw [subUChild_ordVerts] at hw₀_ord_c
      rcases hw₀_ord_c with hw_VK | hw_PK
      · obtain ⟨z, W₁, W₂, hz_att, _, _, hlen12, _, hsup1, _, hord2⟩ :=
          walk_first_exit_subU J_K' hV_K hw_VK (armTargets_subset_subA J_K' he_tar')
            W' hW'_p hW'_ord
        obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J_K' V_K).mp ho_VK
        have h2_le := two_le_walk_otherRed_to_mainArm J_K'
          (hall z (Or.inr hz_att) ▸ hv₀) he_tar' W₂ hord2
        by_cases hz0 : z ∈ subUZeroAtts J_K' V_K
        · have hz1 : J_K'.graph.dist J_K'.root z = 1 := subUZeroAtts_dist hz0
          have hz_mem := J_K'.ordVerts_subset
            (mem_subU_subset_ordVerts J_K' hconn_K htwo_K hV_K (Or.inr hz_att))
          have htri :=
            (J_K'.connected.reachable J_K'.root_mem hz_mem).dist_triangle_left (Sum.inl w)
          have hzw : J_K'.graph.dist z (Sum.inl w) ≤ W₁.length := by
            rw [J_K'.graph.dist_comm]
            exact Graph.Walk.dist_le W₁ (J_K'.ordVerts_subset hw₀_ord')
          omega
        · have hzP : z ∈ subUPosAtts J_K' V_K :=
            (mem_subUPosAtts_of_not_zero J_K' hconn_K htwo_K hV_K (Or.inr hz_att) hz0).resolve_left
              (fun hzV ↦ notMem_subA_of_mem_subU hV_K hzV (subUAtts_mem_subA hz_att))
          have hzw_c : J_c.graph.dist z (Sum.inl w) ≤ W₁.length := by
            have hed1 : ∀ f ∈ W₁.edges, f ∈ subURetainedEdges J_K' V_K := by assumption
            obtain ⟨W₁_c, hlen_c, _, _⟩ :=
              subUChild_lift_real_walk_raw J_K' hconn_K htwo_K hV_K true W₁ hed1
            have hm_w : mapSubUVert J_K' V_K (Sum.inl w) = Sum.inl w :=
              mapSubUVert_of_mem_U J_K' hV_K hw_VK
            have hm_z : mapSubUVert J_K' V_K z = z := mapSubUVert_of_mem_pos J_K' hzP
            have hz_c_mem : z ∈ V(J_c.graph) := J_c.ordVerts_subset
              ((subUChild_ordVerts J_K' hconn_K htwo_K hV_K true) ▸ Or.inr hzP)
            have hle := Graph.Walk.dist_le ((W₁_c.copy hm_w hm_z).reverse) hz_c_mem
            rw [Graph.Walk.length_reverse, Graph.Walk.length_copy, hlen_c] at hle
            exact hle
          have hz1_c : J_c.graph.dist J_c.root z ≤ 1 :=
            subUChild_true_dist_root_le_one J_K' hconn_K htwo_K hV_K hzP
          have hz_c_mem : z ∈ V(J_c.graph) := J_c.ordVerts_subset
            ((subUChild_ordVerts J_K' hconn_K htwo_K hV_K true) ▸ Or.inr hzP)
          have htri :=
            (J_c.connected.reachable J_c.root_mem hz_c_mem).dist_triangle_left (Sum.inl w)
          dsimp only [J_c] at hw₀_dist hecc_c_eq hz1_c htri hzw_c
          omega
      · have hw1_c := subUChild_true_dist_root_le_one J_K' hconn_K htwo_K hV_K hw_PK
        have hK_eq2 : K = 2 := by dsimp only [J_c] at hw₀_dist hecc_c_eq hw1_c; omega
        obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J_K' V_K).mp ho_VK
        have h2_le := two_le_walk_otherRed_to_mainArm J_K'
          (hall (Sum.inl w) (Or.inr (subUPosAtts_mem_att hw_PK)) ▸ hv₀) he_tar' W' hW'_ord
        omega
    omega
  | succ m ih =>
    intro R hRK hRℓ hm J_R hecc hy hmin hsub hEq_ell
    have hK_lt_R : K < R := by omega
    have hR2 : 2 ≤ R := by omega
    obtain ⟨hF_lt, hAp_lt, h2R_lt, _, hstep_eq, _⟩ :=
      extraction_step_bounds (s := K) (R := R) (δ := δ) hK2 (by omega) hδ_2K
    obtain ⟨_, hAp_pred, _, _, _, _⟩ :=
      extraction_step_bounds (s := K) (R := R - 1) (δ := δ) hK2 (by omega) hδ_2K
    obtain ⟨J_R', hC', hconn', htwo', V_R, hV_R, hecc', hy_J', hy_VR, ho_VR, hmin',
        hecc_c_le, hmin_c⟩ :=
      otherRed_step_with_min J_R (le_of_eq hecc) hR2 hF_lt hAp_lt h2R_lt hy hmin
    let J_c := subUChild J_R' hconn' htwo' hV_R true
    have hy_c : Sum.inl E.y ∈ J_c.ordVerts :=
      (subUChild_ordVerts J_R' hconn' htwo' hV_R true) ▸ Or.inl hy_VR
    have hecc_c_eq : J_c.graph.ecc J_c.root = R - 1 :=
      subUChild_true_ecc_eq_of_le J_c hecc_c_le hAp_pred hy_c (by dsimp only [J_c]; omega)
    have hsub_c : R - 1 < ℓ → J_c.ordVerts ⊆ V(E.U') := fun _ ↦ by
      by_cases hlt : R < ℓ
      · intro z hz
        rw [subUChild_ordVerts] at hz
        have hz' := mem_subU_subset_ordVerts J_R' hconn' htwo' hV_R
          (hz.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h))
        exact hsub hlt (hC'.ordVerts_sub hz')
      · have hR_eq : R = ℓ := by omega
        exact subUChild_true_ordVerts_sub_U E (hEq_ell hR_eq ▸ hC'.toCase1Chain)
          hconn' htwo' hV_R ho_VR
    have hmin_c' : boundA (R - 1) - δ ≤
        candMinLen J_c (rootedOrient true J_c) (R - 1) 0 (Sum.inl E.y) := by
      dsimp only [J_c]; omega
    obtain ⟨w, hwU, hw_c, hw_dist_c, hfar_c⟩ :=
      ih (R - 1) (by omega) (by omega) (by omega) J_c hecc_c_eq hy_c hmin_c' hsub_c
        (fun h ↦ by omega)
    have hw_ord' : Sum.inl w ∈ J_R'.ordVerts :=
      mem_subU_subset_ordVerts J_R' hconn' htwo' hV_R <| by
        rw [subUChild_ordVerts] at hw_c
        exact hw_c.elim Or.inl fun h ↦ Or.inr (subUPosAtts_mem_att h)
    have hw_ord : Sum.inl w ∈ J_R.ordVerts := hC'.ordVerts_sub hw_ord'
    have hw_dist' : J_R'.graph.dist J_R'.root (Sum.inl w) = R := by
      have h1 : J_R'.graph.dist J_R'.root (Sum.inl w) ≤ R :=
        hecc' ▸ J_R'.connected.dist_le_ecc J_R'.root_mem (J_R'.ordVerts_subset hw_ord')
      have h2 := (subUChild_dist_le J_R' hconn' htwo' hV_R true
        ((subUChild_ordVerts J_R' hconn' htwo' hV_R true) ▸ hw_c)).1
      dsimp only [J_c] at hw_dist_c
      omega
    have hw_dist : J_R.graph.dist J_R.root (Sum.inl w) = R :=
      (hC'.dist_eq (Sum.inl w) (J_R'.ordVerts_subset hw_ord')).symm.trans hw_dist'
    have hw_VR : Sum.inl w ∈ V(V_R) := by
      rw [subUChild_ordVerts] at hw_c
      rcases hw_c with hwV | hwP
      · exact hwV
      · exfalso
        have hw1 := subUChild_true_dist_root_le_one J_R' hconn' htwo' hV_R hwP
        dsimp only [J_c] at hw_dist_c hw1; omega
    refine ⟨w, hwU, hw_ord, hw_dist, fun e he_tar W hW_p hW_ord ↦ ?_⟩
    obtain ⟨W', hW'_p, hW'_len, he_tar', hW'_ord⟩ :=
      transfer_ordWalk_case1 hC' (J_R'.ordVerts_subset hw_ord') he_tar W hW_p hW_ord
    obtain ⟨z, W₁, W₂, hz_att, hW₁_p, _, hlen12, _, hsup1, hed1, hord2⟩ :=
      walk_first_exit_subU J_R' hV_R hw_VR (armTargets_subset_subA J_R' he_tar')
        W' hW'_p hW'_ord
    obtain ⟨v₀, hv₀, hall⟩ := (isOtherRedComp_def J_R' V_R).mp ho_VR
    have h2_le := two_le_walk_otherRed_to_mainArm J_R'
      (hall z (Or.inr hz_att) ▸ hv₀) he_tar' W₂ hord2
    have hgoal : 2 * R - K ≤ W'.length := by
      by_cases hz0 : z ∈ subUZeroAtts J_R' V_R
      · have hz1 : J_R'.graph.dist J_R'.root z = 1 := subUZeroAtts_dist hz0
        have hz_mem := J_R'.ordVerts_subset
          (mem_subU_subset_ordVerts J_R' hconn' htwo' hV_R (Or.inr hz_att))
        have htri := (J_R'.connected.reachable J_R'.root_mem hz_mem).dist_triangle_left (Sum.inl w)
        have hzw : J_R'.graph.dist z (Sum.inl w) ≤ W₁.length := by
          rw [J_R'.graph.dist_comm]
          exact Graph.Walk.dist_le W₁ (J_R'.ordVerts_subset hw_ord')
        have hW₁_ge : R - 1 ≤ W₁.length := by omega
        obtain ⟨r_zy, hr_len, hr_root⟩ := walk_from_zeroAtt_to_y' hV_R ho_VR hy_VR hy_J' hz0
        let : DecidableEq (V ⊕ ℕ) := Classical.typeDecidableEq _
        let w_ey : J_R'.graph.Walk e (Sum.inl E.y) := (W₂.reverse.append r_zy).bypass
        have hw_ey_root : J_R'.root ∉ w_ey.support := fun hm ↦ by
          dsimp only [w_ey] at hm
          have hm' := (W₂.reverse.append r_zy).support_bypass_subset_support hm
          rw [Graph.Walk.support_append, List.mem_append, Graph.Walk.support_reverse,
            List.mem_reverse] at hm'
          rcases hm' with hm2 | hm_r
          · exact ((mem_ordVerts_iff J_R').mp (hord2 J_R'.root hm2)).2.1 rfl
          · exact hr_root (List.mem_of_mem_tail hm_r)
        obtain ⟨q, hq_c, hq_len, -⟩ := lem_positive_attachment_path J_R' (le_of_eq hecc') hy_J'
          he_tar' (W₂.reverse.append r_zy).bypass_isPath hw_ey_root
        have hq_min : boundA R - δ ≤ q.length := hmin'.trans (candMinLen_le hq_c)
        have hw_ey_len :
            (W₂.reverse.append r_zy).bypass.length ≤
              W₂.length + (J_R'.graph.dist J_R'.root (Sum.inl E.y) - 1) := by
          have hlb := (W₂.reverse.append r_zy).length_bypass_le_length
          rw [Graph.Walk.length_append, Graph.Walk.length_reverse, hr_len] at hlb
          exact hlb
        have hzy_pos : 1 ≤ J_R'.graph.dist J_R'.root (Sum.inl E.y) := ord_pos_dist_step hy_J'
        have hzy_R : J_R'.graph.dist J_R'.root (Sum.inl E.y) ≤ R :=
          hecc' ▸ J_R'.connected.dist_le_ecc J_R'.root_mem (J_R'.ordVerts_subset hy_J')
        have hQ_ineq : boundA R - δ ≤
            boundI R (J_R'.graph.dist J_R'.root (Sum.inl E.y)) + 2 * W₂.length := by
          omega
        have hstep_pos := (extraction_positive_att_step_nat hzy_pos hzy_R hQ_ineq).2
        omega
      · have hzP : z ∈ subUPosAtts J_R' V_R :=
          (mem_subUPosAtts_of_not_zero J_R' hconn' htwo' hV_R (Or.inr hz_att) hz0).resolve_left
            (fun hzV ↦ notMem_subA_of_mem_subU hV_R hzV (subUAtts_mem_subA hz_att))
        obtain ⟨W₁_c, hlen_c, hsup_c, _⟩ :=
          subUChild_lift_real_walk_raw J_R' hconn' htwo' hV_R true W₁ hed1
        have hm_w : mapSubUVert J_R' V_R (Sum.inl w) = Sum.inl w :=
          mapSubUVert_of_mem_U J_R' hV_R hw_VR
        have hm_z : mapSubUVert J_R' V_R z = z := mapSubUVert_of_mem_pos J_R' hzP
        let W₁_c' : J_c.graph.Walk (Sum.inl w) z := W₁_c.copy hm_w hm_z
        have hW₁_sup_not0 : ∀ u ∈ W₁.support, u ∉ subUZeroAtts J_R' V_R := fun u hu hu0 ↦ by
          rcases hsup1 u hu with huV | rfl
          · exact notMem_subA_of_mem_subU hV_R huV (subUAtts_mem_subA (subUZeroAtts_mem_att hu0))
          · exact hz0 hu0
        have hW₁_c_p : W₁_c'.IsPath := by
          rw [Graph.Walk.isPath_def, Graph.Walk.support_copy, hsup_c]
          exact List.Nodup.map_on (fun a ha b hb hab ↦ by
            rw [mapSubUVert_of_notMem_zero J_R' (hW₁_sup_not0 a ha),
              mapSubUVert_of_notMem_zero J_R' (hW₁_sup_not0 b hb)] at hab
            exact hab) hW₁_p.support_nodup
        have hW₁_c_ord : ∀ u ∈ W₁_c'.support, u ∈ J_c.ordVerts := fun u hu ↦ by
          rw [Graph.Walk.support_copy, hsup_c, List.mem_map] at hu
          rcases hu with ⟨u₀, hu₀, rfl⟩
          rw [mapSubUVert_of_notMem_zero J_R' (hW₁_sup_not0 u₀ hu₀), subUChild_ordVerts]
          exact (hsup1 u₀ hu₀).elim Or.inl fun h ↦ Or.inr (h ▸ hzP)
        have hz_tar_c : z ∈ J_c.armTargets :=
          (subUChild_armTargets J_R' hconn' htwo' hV_R true) ▸ hzP
        have hbound_c := hfar_c z hz_tar_c W₁_c' hW₁_c_p hW₁_c_ord
        have hlen_eq : W₁_c'.length = W₁.length := by rw [Graph.Walk.length_copy, hlen_c]
        omega
    omega

end ExtractionHelpers

section FarthestExtractionTheorem

private lemma first_exit_simple_walk' {V : Type*} {G : SimpleGraph V} {U : Set V}
    {a b : V} (ha : a ∈ U) (hb : b ∉ U) (W : G.Walk a b) (hW_p : W.IsPath) :
    ∃ (e : V) (W₁ : G.Walk a e) (W₂ : G.Walk e b),
      e ∉ U ∧ (∃ u ∈ U, G.Adj u e) ∧ W₁.IsPath ∧ W₁.support ⊆ W.support ∧
      (∀ z ∈ W₁.support, z = e ∨ z ∈ U) ∧ W₁.length + W₂.length = W.length := by
  induction W with
  | nil => exact (hb ha).elim
  | @cons a c b hadj q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hW_p
    by_cases hc : c ∈ U
    · obtain ⟨e, W₁, W₂, he_not, he_att, hW₁_p, hsub, hsup, hlen⟩ := ih hc hb hW_p.1
      refine ⟨e, .cons hadj W₁, W₂, he_not, he_att,
        (SimpleGraph.Walk.cons_isPath_iff hadj W₁).mpr ⟨hW₁_p, fun hm ↦ hW_p.2 (hsub hm)⟩,
        fun z hz ↦ ?_, fun z hz ↦ ?_, by simp [SimpleGraph.Walk.length_cons]; omega⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (fun h ↦ hsub h)
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h ↦ Or.inr (h ▸ ha)) (hsup z)
    · refine ⟨c, .cons hadj .nil, q, hc, ⟨a, ha, hadj⟩,
        by simp [SimpleGraph.Walk.cons_isPath_iff, hadj.ne], fun z hz ↦ ?_, fun z hz ↦ ?_,
        by simp [Nat.add_comm]⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
        exact hz.elim Or.inl (fun h ↦ Or.inr (h ▸ q.start_mem_support))
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz.elim (fun h ↦ Or.inr (h ▸ ha)) Or.inl

/-- Lemma 5.1 (`\label{lem:farthest-extraction}`, `new.tex` lines 442–471): when the saving `δ`
of a `CoreState G p` lies in the deficit range `δ + 9 ≤ r + t`, there exist a connected vertex
set `U`, an attachment `ξ` of `U` with `G.dist p ξ = t + 2`, and a farthest vertex `w ∈ U` with
`G.dist p w = radNat G` and `G.dist ξ w = ℓ`, satisfying the real `ξ`-tree path bounds, the
`2ℓ - (⌊δ / 2⌋ + 2)` lower bound for paths in `U` to other attachments, and an internal `ξ`–`w`
geodesic inside `U`. -/
theorem lem_farthest_extraction {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hbridge : ∀ e, ¬ G.IsBridge e) (_hd3 : 3 ≤ G.diam)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p : V} (hp : p ∈ G.center) (S : CoreState G p)
    (hδ_hi : coreSaving hG hbridge heven hp S + 9 ≤
      halfDiam G.diam + excessRad G.diam (radNat G)) :
    let δ := coreSaving hG hbridge heven hp S
    let K := δ / 2 + 2
    ∃ (U : Set V) (ξ w : V) (Q_pξ : G.Walk p ξ) (Q_ξw : G.Walk ξ w),
      (G.induce U).Connected ∧
      ξ ∉ U ∧ (∃ u ∈ U, G.Adj u ξ) ∧ w ∈ U ∧
      G.dist p ξ = rebuiltPrefixLen G.diam (radNat G) ∧
      G.dist p w = radNat G ∧
      G.dist ξ w = rebuiltBranchLen G.diam ∧
      Q_pξ.length = rebuiltPrefixLen G.diam (radNat G) ∧
      Q_ξw.length = rebuiltBranchLen G.diam ∧
      (∀ z ∈ Q_ξw.support, z = ξ ∨ z ∈ U) ∧
      (∀ v, (v ∈ U ∨ (v ∉ U ∧ ∃ u ∈ U, G.Adj u v)) → ∃ R_ξv : G.Walk ξ v,
        rebuiltPrefixLen G.diam (radNat G) + R_ξv.length = G.dist p v ∧
        R_ξv.length ≤ rebuiltBranchLen G.diam) ∧
      (∀ e, e ∉ U → (∃ u ∈ U, G.Adj u e) → e ≠ ξ → ∀ R_we : G.Walk w e, R_we.IsPath →
        (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ U) →
        2 * rebuiltBranchLen G.diam - K ≤ R_we.length) := by
  classical
  dsimp only
  let r := halfDiam G.diam
  let t := excessRad G.diam (radNat G)
  let ε := diamParity G.diam
  let δ := coreSaving hG hbridge heven hp S
  let K := δ / 2 + 2
  let ℓ := rebuiltBranchLen G.diam
  have htr : t ≤ r := excessRad_le_halfDiam hG
  obtain ⟨_, _, _, hK2, _, hℓ3, hKℓ, _, hδ_2ℓ⟩ := deficit_range_params (ε := ε) htr hδ_hi
  have hℓ_val : ℓ = r + ε - 2 := rebuiltBranchLen_def G.diam
  rw [← hℓ_val] at hℓ3 hKℓ hδ_2ℓ
  have hδ_2K : δ ≤ 2 * K - 3 := by dsimp only [K]; omega
  obtain ⟨E⟩ := exists_extractionBranchInit hG hbridge heven hp S hδ_hi
  let ξ := E.xi hℓ3 hδ_2ℓ
  have hξ_spec := E.xi_spec hℓ3 hδ_2ℓ
  have hξ_dist : G.dist p ξ = rebuiltPrefixLen G.diam (radNat G) := E.xi_dist hℓ3 hδ_2ℓ
  have hsum := rebuiltPrefixLen_add_rebuiltBranchLen hG hp hξ_dist
  have hℓ_ecc := E.childEll_ecc_eq hℓ3 hδ_2ℓ
  obtain ⟨w, hwU, hw_ell, hw_dist_ell, hfar_ell⟩ :=
    extraction_tower_up E hK2 hKℓ hδ_2K (ℓ - K) ℓ (by omega) le_rfl rfl E.childEll
      hℓ_ecc E.hy_childEll E.hJℓ_min (fun h ↦ (lt_irrefl _ h).elim) (fun _ ↦ rfl)
  have hwU' : Sum.inl w ∈ V(E.U') := E.mem_realU_iff.mp hwU
  have hw_dist_J' : E.J'.graph.dist E.J'.root (Sum.inl w) = ℓ + 1 := by
    have h1 := (subUChild_dist_le E.J' E.hconn' E.htwo' E.hU' false (Or.inl hwU')).2 rfl
    have hw_ord' := mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl hwU')
    have hpos := ord_pos_dist_step hw_ord'
    change E.childEll.graph.dist E.childEll.root (Sum.inl w) =
      E.J'.graph.dist E.J'.root (Sum.inl w) - 1 at h1
    omega
  have hw_dist_G : G.dist p w = radNat G := by
    obtain ⟨hd_eq, hd_ge⟩ := E.hdepth w (Or.inl hwU')
    rw [rebuiltPrefixLen_def, rebuiltBranchLen_def] at hsum
    dsimp only [ℓ] at hw_dist_J'
    omega
  have hfar_real : ∀ e, e ∉ E.realU → (∃ u ∈ E.realU, G.Adj u e) → e ≠ ξ →
      ∀ R_we : G.Walk w e, R_we.IsPath →
      (∀ z ∈ R_we.support, z = w ∨ z = e ∨ z ∈ E.realU) →
      2 * ℓ - K ≤ R_we.length := by
    intro e he_not he_adj he_ne R_we hR_p hR_sup
    have he_att : Sum.inl e ∈ subUAtts E.J' E.U' := E.att_iff_mem_subUAtts.mp ⟨he_not, he_adj⟩
    have he_tar_ell : Sum.inl e ∈ E.childEll.armTargets :=
      E.posAtt_mem_childEll_armTargets hℓ3 hδ_2ℓ he_not he_adj he_ne
    have he_pos : Sum.inl e ∈ subUPosAtts E.J' E.U' := by
      rwa [ExtractionBranchInit.childEll_def, subUChild_armTargets] at he_tar_ell
    have hsup_U_pos : ∀ z ∈ R_we.support, Sum.inl z ∈ V(E.U') ∪ subUPosAtts E.J' E.U' := by
      intro z hz
      rcases hR_sup z hz with rfl | rfl | hzU
      · exact Or.inl hwU'
      · exact Or.inr he_pos
      · exact Or.inl (E.mem_realU_iff.mp hzU)
    have hsup_not0 : ∀ z ∈ R_we.support, Sum.inl z ∉ subUZeroAtts E.J' E.U' := fun z hz hz0 ↦ by
      rcases hsup_U_pos z hz with hzU | hzP
      · exact notMem_subA_of_mem_subU E.hU' hzU (subUAtts_mem_subA (subUZeroAtts_mem_att hz0))
      · have := subUPosAtts_dist hzP; have := subUZeroAtts_dist hz0; omega
    have hwalk_J' : ∀ a b : V, G.Adj a b → a ∈ R_we.support → b ∈ R_we.support →
        E.J'.graph.IsLink (Sum.inl s(a, b)) (Sum.inl a) (Sum.inl b) ∧
        Sum.inl s(a, b) ∈ subURetainedEdges E.J' E.U' := by
      intro a b hadj ha_sup hb_sup
      have ha_or_b : a ∈ E.realU ∨ b ∈ E.realU := by
        rcases hR_sup a ha_sup with rfl | rfl | haU
        · exact Or.inl hwU
        · rcases hR_sup b hb_sup with rfl | rfl | hbU
          · exact Or.inr hwU
          · exact (hadj.ne rfl).elim
          · exact Or.inr hbU
        · exact Or.inl haU
      have hlink_of_U : ∀ x y : V, x ∈ E.realU → G.Adj x y →
          (y ∈ E.realU ∨ Sum.inl y ∈ subUAtts E.J' E.U') →
          E.J'.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl y) ∧
          Sum.inl s(x, y) ∈ subURetainedEdges E.J' E.U' := by
        intro x y hxU hxy hy_mem
        have hxU' : Sum.inl x ∈ V(E.U') := E.mem_realU_iff.mp hxU
        have hxC₀ := E.mem_realU_notMem_C₀_armTargets hxU
        have hx_ord := mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' (Or.inl hxU')
        have hy_mem' : Sum.inl y ∈ V(E.U') ∪ subUAtts E.J' E.U' :=
          hy_mem.imp (fun h ↦ E.mem_realU_iff.mp h) id
        have hy_ord : Sum.inl y ∈ E.J'.ordVerts :=
          mem_subU_subset_ordVerts E.J' E.hconn' E.htwo' E.hU' hy_mem'
        have hy_in_0 : y ∈ E.C₀ ∨ Sum.inl y ∈ E.J₀.armTargets := by
          have := E.hC'.ordVerts_sub hy_ord
          rw [E.hA₀.ordVerts_eq] at this
          rcases this with ⟨y', hy', hyq⟩ | htar
          · exact Or.inl ((Sum.inl.inj hyq) ▸ hy')
          · exact Or.inr htar
        have hl₀ := (E.hA₀.exit_complete x hxC₀ y hxy).1 hy_in_0
        have hnr_sup' : ∀ u ∈ hl₀.toWalk.support, u ≠ E.J₀.root := fun u hu ↦ by
          rw [Graph.IsLink.support_toWalk] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          exact hu.elim (· ▸ E.hC'.root_eq ▸ ((mem_ordVerts_iff E.J').mp hx_ord).2.1)
            (· ▸ E.hC'.root_eq ▸ ((mem_ordVerts_iff E.J').mp hy_ord).2.1)
        obtain ⟨_, he_sub⟩ := E.hC'.lift_avoiding_root hl₀.toWalk (E.J'.ordVerts_subset hx_ord)
          (E.hC'.root_eq ▸ ((mem_ordVerts_iff E.J').mp hx_ord).2.1) hnr_sup'
        have hl' : E.J'.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl y) :=
          (E.hC'.le.isLink_iff (he_sub _ (by simp))).mpr hl₀
        exact ⟨hl', mem_subURetainedEdges_iff.mpr ⟨hl'.edge_mem, Sum.inl x, hxU', Sum.inl y, hl'⟩⟩
      have hmem_pair : ∀ z ∈ R_we.support, z ∈ E.realU ∨ Sum.inl z ∈ subUAtts E.J' E.U' :=
        fun z hz ↦ (hsup_U_pos z hz).imp
          (fun h ↦ E.mem_realU_iff.mpr h) (fun h ↦ subUPosAtts_mem_att h)
      rcases ha_or_b with haU | hbU
      · exact hlink_of_U a b haU hadj (hmem_pair b hb_sup)
      · obtain ⟨hl', hed'⟩ := hlink_of_U b a hbU hadj.symm (hmem_pair a ha_sup)
        rw [Sym2.eq_swap] at hl' hed'
        exact ⟨hl'.symm, hed'⟩
    have build_walk_J' : ∀ {a b : V} (W : G.Walk a b),
        (∀ z ∈ W.support, z ∈ R_we.support) →
        ∃ W' : E.J'.graph.Walk (Sum.inl a) (Sum.inl b),
          W'.length = W.length ∧ W'.support = W.support.map Sum.inl ∧
          (∀ f ∈ W'.edges, f ∈ subURetainedEdges E.J' E.U') := by
      intro a b W; induction W with
      | nil =>
        intro _
        exact ⟨.nil, by simp [Graph.Walk.length_nil, SimpleGraph.Walk.length_nil],
          by simp [Graph.Walk.support_nil, SimpleGraph.Walk.support_nil], fun _ h ↦ by simp at h⟩
      | @cons a c b hadj q ih =>
        intro hsub
        obtain ⟨hl', hed'⟩ :=
          hwalk_J' a c hadj (hsub a (by simp)) (hsub c (by simp [q.start_mem_support]))
        obtain ⟨q', hql, hqs, hqe⟩ := ih fun z hz ↦ hsub z (by simp [hz])
        refine ⟨.cons (Sum.inl s(a, c)) hl' q', by simp [hql], by simp [hqs], fun f hf ↦ ?_⟩
        rw [Graph.Walk.edges_cons, List.mem_cons] at hf
        exact hf.elim (· ▸ hed') (hqe f)
    obtain ⟨W_J', hWJ_len, hWJ_sup, hWJ_ed⟩ := build_walk_J' R_we (fun _ h ↦ h)
    obtain ⟨W_ell0, hW_ell_len, hW_ell_sup, -⟩ :=
      subUChild_lift_real_walk_raw E.J' E.hconn' E.htwo' E.hU' false W_J' hWJ_ed
    have hm_w : mapSubUVert E.J' E.U' (Sum.inl w) = Sum.inl w :=
      mapSubUVert_of_mem_U E.J' E.hU' hwU'
    have hm_e : mapSubUVert E.J' E.U' (Sum.inl e) = Sum.inl e :=
      mapSubUVert_of_mem_pos E.J' he_pos
    let W_ell : (subUChild E.J' E.hconn' E.htwo' E.hU' false).graph.Walk (Sum.inl w) (Sum.inl e) :=
      W_ell0.copy hm_w hm_e
    have hW_ell_sup' : W_ell.support = R_we.support.map Sum.inl := by
      dsimp only [W_ell]
      rw [Graph.Walk.support_copy, hW_ell_sup, hWJ_sup, List.map_map]
      refine List.map_congr_left fun z hz ↦ ?_
      exact mapSubUVert_of_notMem_zero E.J' (hsup_not0 z hz)
    have hW_ell_p : W_ell.IsPath := by
      rw [Graph.Walk.isPath_def, hW_ell_sup']
      exact hR_p.support_nodup.map Sum.inl_injective
    have hW_ell_ord :
        ∀ z ∈ W_ell.support, z ∈ (subUChild E.J' E.hconn' E.htwo' E.hU' false).ordVerts :=
        fun z hz ↦ by
      rw [hW_ell_sup', List.mem_map] at hz
      rcases hz with ⟨z₀, hz₀, rfl⟩
      rw [subUChild_ordVerts]
      exact hsup_U_pos z₀ hz₀
    have hfar_ell' := hfar_ell
    rw [ExtractionBranchInit.childEll_def] at hfar_ell'
    have he_tar_ell' : Sum.inl e ∈ (subUChild E.J' E.hconn' E.htwo' E.hU' false).armTargets := by
      simpa only [← ExtractionBranchInit.childEll_def] using he_tar_ell
    have hbd := hfar_ell' (Sum.inl e) he_tar_ell' W_ell hW_ell_p hW_ell_ord
    have hlen_eq : W_ell.length = R_we.length := by
      dsimp only [W_ell]; rw [Graph.Walk.length_copy, hW_ell_len, hWJ_len]
    dsimp only [W_ell] at hbd hlen_eq
    omega
  obtain ⟨R_ξw, hR_ξw_p, hR_ξw_add, hR_ξw_le⟩ :=
    E.xi_tree_path hG hp hℓ3 hδ_2ℓ (Or.inl hwU)
  have hξw_dist : G.dist ξ w = ℓ := by
    have h1 : G.dist ξ w ≤ ℓ := (SimpleGraph.dist_le R_ξw).trans hR_ξw_le
    have h2 : G.dist p w ≤ G.dist p ξ + G.dist ξ w := hG.dist_triangle
    dsimp only [ℓ] at h1 ⊢
    omega
  obtain ⟨Q_pξ, _, hQ_pξ⟩ := hG.exists_path_of_dist p ξ
  obtain ⟨Q_ξw, hQ_ξw_p, hQ_ξw⟩ := hG.exists_path_of_dist ξ w
  have hQ_ξw_sup : ∀ z ∈ Q_ξw.support, z = ξ ∨ z ∈ E.realU := fun z hz ↦ by
    by_contra hnot
    push Not at hnot
    have hz_rev : z ∈ Q_ξw.reverse.support := by
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    let Q' : G.Walk w z := Q_ξw.reverse.takeUntil z hz_rev
    have hQ'_p : Q'.IsPath := hQ_ξw_p.reverse.takeUntil hz_rev
    obtain ⟨e, W₁, _, he_not, he_adj, hW₁_p, hW₁_sub, hsup1, hlen12⟩ :=
      first_exit_simple_walk' hwU hnot.2 Q' hQ'_p
    have he_ne_xi : e ≠ ξ := fun heq ↦ by
      subst heq
      have hξ_Q' : ξ ∈ Q'.support := hW₁_sub W₁.end_mem_support
      have hnd := hQ_ξw_p.reverse.support_nodup
      rw [← Q_ξw.reverse.take_spec hz_rev, SimpleGraph.Walk.support_append,
        List.nodup_append] at hnd
      have hξ_tail : ξ ∈ (Q_ξw.reverse.dropUntil z hz_rev).support.tail := by
        cases hD : Q_ξw.reverse.dropUntil z hz_rev with
        | nil => exact (hnot.1 rfl).elim
        | cons _ q => simp [q.end_mem_support]
      exact hnd.2.2 ξ hξ_Q' ξ hξ_tail rfl
    have hfar := hfar_real e he_not he_adj he_ne_xi W₁ hW₁_p
      (fun u hu ↦ Or.inr (hsup1 u hu))
    have hQ'_le : Q'.length ≤ Q_ξw.reverse.length :=
      Q_ξw.reverse.length_takeUntil_le_length hz_rev
    have hlen1_le : W₁.length ≤ ℓ := by
      rw [SimpleGraph.Walk.length_reverse] at hQ'_le
      dsimp only [ℓ]; omega
    omega
  exact ⟨E.realU, ξ, w, Q_pξ, Q_ξw, E.realU_connected, hξ_spec.2.2.2.2.1, hξ_spec.2.2.2.2.2,
    hwU, hξ_dist, hw_dist_G, hξw_dist, hQ_pξ.trans hξ_dist, hQ_ξw.trans hξw_dist, hQ_ξw_sup,
    fun _ hv ↦ let ⟨r, _, h1, h2⟩ := E.xi_tree_path hG hp hℓ3 hδ_2ℓ hv; ⟨r, h1, h2⟩, hfar_real⟩

end FarthestExtractionTheorem

end Papers.arxiv_2610_09648

