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

public import Papers.arxiv_2610_09648.RootedSubUChild

/-!
# Case 3 Child Ambient Invariant and Orientation Gluing (`arXiv:2610.09648`)

Proves the ambient invariant `subUChild_isAmbientAux` and glues `subA_orient` with Case 3 child
orientations `oU` into a global orientation `subU_glueOrientation` of `J.graph` with exact
restriction and retained-edge agreement for Section 3 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`), under standard Lean
axioms.

## Source correspondence

* `new.tex`, Section 3 (`\label{lem:rooted-orientations}`,
  lines 236–246; `\label{lem:ambient-savings}`, lines 270–300).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2610_09648
open Set
open scoped Graph Sym2 ArmedRootedGraph

section AmbientAndGluing

lemma subUChild_ordVert_ne_subURoot {α β : Type*} (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {u : α ⊕ ℕ} (hu : u ∈ V(U) ∪ subUPosAtts J U) : u ≠ subURoot J := fun h ↦ by
  have h1 : u ∈ (subUChild J hconn htwo hU rule2).ordVerts :=
    (subUChild_ordVerts J hconn htwo hU rule2) ▸ hu
  exact (subUChild J hconn htwo hU rule2).root_notMem_ordVerts
    ((subUChild_root J hconn htwo hU rule2).symm ▸ h ▸ h1)

lemma subUChild_isAmbientAux {V : Type*} {G : SimpleGraph V} {C : Set V}
    {J : ArmedRootedGraph V (Sym2 V)} (hA : IsAmbientAux G J C)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (V ⊕ ℕ) (Sym2 V ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) :
    IsAmbientAux G (subUChild J hconn htwo hU rule2) {x : V | Sum.inl x ∈ V(U)} where
  root_notMem_inl := by
    rw [subUChild_root]; rintro ⟨x, hxU, heq⟩
    exact subUChild_ordVert_ne_subURoot J hconn htwo hU rule2 (Or.inl hxU) heq
  ordVerts_eq := by
    rw [subUChild_ordVerts, subUChild_armTargets]; congr 1; ext u; constructor
    · intro huU
      obtain ⟨x, rfl⟩ := J.ordVerts_eq_inl (mem_subU_subset_ordVerts J hconn htwo hU (Or.inl huU))
      exact ⟨x, huU, rfl⟩
    · rintro ⟨x, hxU, rfl⟩; exact hxU
  armTargets_notMem := fun s hs hmem ↦ by
    rw [subUChild_armTargets] at hs
    exact notMem_subA_of_mem_subU hU hmem (subUAtts_mem_subA (subUPosAtts_mem_att hs))
  inl_edge_spec := fun e he ↦ by
    rw [subUChild_root]
    have he_ret := (inl_mem_edgeSet_subUChild_iff J hconn htwo hU rule2 e).mp he
    have heJ : Sum.inl e ∈ E(J.graph) := subURetainedEdges_subset_edgeSet J U he_ret
    obtain ⟨_, x₀, hx₀U, y₀, hl₀⟩ := mem_subURetainedEdges_iff.mp he_ret
    have hx₀_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hx₀U)
    have hy₀_ord := mem_subU_subset_ordVerts J hconn htwo hU
      (subU_edges_ordEdges J hconn htwo hU hl₀ hx₀U).2
    rcases hA.inl_edge_spec e heJ with ⟨x, y, _, _, hl, hadj, rfl⟩ | ⟨_, _, hl, -⟩
    · have hpair : (x₀ = Sum.inl x ∧ y₀ = Sum.inl y) ∨ (x₀ = Sum.inl y ∧ y₀ = Sum.inl x) :=
        hl₀.eq_and_eq_or_eq_and_eq hl
      have step : ∀ a b : V, Sum.inl a ∈ V(U) →
          J.graph.IsLink (Sum.inl s(a, b)) (Sum.inl a) (Sum.inl b) → G.Adj a b →
          (∃ u v : V, Sum.inl u ≠ subURoot J ∧ Sum.inl v ≠ subURoot J ∧
            (subUChild J hconn htwo hU rule2).graph.IsLink (Sum.inl s(a, b))
              (Sum.inl u) (Sum.inl v) ∧ G.Adj u v ∧ s(a, b) = s(u, v)) ∨
          (∃ u ∈ {z : V | Sum.inl z ∈ V(U)},
            (subUChild J hconn htwo hU rule2).graph.IsLink (Sum.inl s(a, b))
              (Sum.inl u) (subURoot J) ∧ ∃ v ∉ {z : V | Sum.inl z ∈ V(U)},
              G.Adj u v ∧ s(a, b) = s(u, v)) := fun a b haU hlab hadj_ab ↦ by
        have hb_or := (subU_edges_ordEdges J hconn htwo hU hlab haU).2
        have hret' : Sum.inl s(a, b) ∈ subURetainedEdges J U :=
          mem_subURetainedEdges_iff.mpr ⟨hlab.edge_mem, Sum.inl a, haU, Sum.inl b, hlab⟩
        by_cases hb0 : Sum.inl b ∈ subUZeroAtts J U
        · refine Or.inr ⟨a, haU, ?_, b, fun hbU ↦ notMem_subA_of_mem_subU hU hbU
              (subUAtts_mem_subA (subUZeroAtts_mem_att hb0)), hadj_ab, rfl⟩
          have hl_c := subUChild_isLink_inl_of_retained J hconn htwo hU rule2 hret' hlab
          rwa [mapSubUVert_of_mem_U J hU haU, mapSubUVert_of_mem_zero J hb0] at hl_c
        · have hb_ord_U : Sum.inl b ∈ V(U) ∪ subUPosAtts J U := by
            rcases hb_or with hbU | hbA
            · exact Or.inl hbU
            · have hb_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hbA)
              have hpos := (J.connected.reachable J.root_mem
                (J.ordVerts_subset hb_ord)).pos_dist_of_ne
                  (Ne.symm ((mem_ordVerts_iff J).mp hb_ord).2.1)
              have hne1 : J.graph.dist J.root (Sum.inl b) ≠ 1 := fun h ↦
                hb0 (mem_subUZeroAtts_iff.mpr ⟨hbA, h⟩)
              exact Or.inr (mem_subUPosAtts_iff.mpr ⟨hbA, by omega⟩)
          refine Or.inl ⟨a, b,
            subUChild_ordVert_ne_subURoot J hconn htwo hU rule2 (Or.inl haU),
            subUChild_ordVert_ne_subURoot J hconn htwo hU rule2 hb_ord_U, ?_, hadj_ab, rfl⟩
          have hl_c := subUChild_isLink_inl_of_retained J hconn htwo hU rule2 hret' hlab
          rwa [mapSubUVert_of_mem_U J hU haU, mapSubUVert_of_notMem_zero J hb0] at hl_c
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact step x y hx₀U hl hadj
      · simpa only [Sym2.eq_swap] using step y x hx₀U (by rw [Sym2.eq_swap]; exact hl.symm)
          hadj.symm
    · rcases hl₀.eq_and_eq_or_eq_and_eq hl with ⟨_, hr⟩ | ⟨hr, _⟩
      · exact (J.root_notMem_ordVerts (hr ▸ hy₀_ord)).elim
      · exact (J.root_notMem_ordVerts (hr ▸ hx₀_ord)).elim
  exit_complete := fun x hxU y hadj ↦ by
    rw [subUChild_root, subUChild_armTargets]
    have hx_ord : Sum.inl x ∈ J.ordVerts := mem_subU_subset_ordVerts J hconn htwo hU (Or.inl hxU)
    have hxC : x ∈ C := by
      have hx' := hx_ord; rw [hA.ordVerts_eq] at hx'
      rcases hx' with ⟨x', hx', hxx⟩ | hxT
      · exact (Sum.inl.inj hxx) ▸ hx'
      · exact (notMem_subA_of_mem_subU hU hxU (armTargets_subset_subA J hxT)).elim
    have hy_orC : y ∈ C ∨ Sum.inl y ∈ J.armTargets := by_contra fun hnot ↦ by
      have hrn : Sum.inl x ∈ rootNeighbors J :=
        (mem_rootNeighbors_iff J _).mpr ⟨_, ((hA.exit_complete x hxC y hadj).2 hnot).symm⟩
      exact notMem_subA_of_mem_subU hU hxU (rootNeighbors_subset_subA J hconn htwo hrn)
    have hlJ : J.graph.IsLink (Sum.inl s(x, y)) (Sum.inl x) (Sum.inl y) :=
      (hA.exit_complete x hxC y hadj).1 hy_orC
    have he_ret : Sum.inl s(x, y) ∈ subURetainedEdges J U :=
      mem_subURetainedEdges_iff.mpr ⟨hlJ.edge_mem, Sum.inl x, hxU, Sum.inl y, hlJ⟩
    have hl_c := subUChild_isLink_inl_of_retained J hconn htwo hU rule2 he_ret hlJ
    rw [mapSubUVert_of_mem_U J hU hxU] at hl_c
    have hy_in := (subU_edges_ordEdges J hconn htwo hU hlJ hxU).2
    constructor
    · rintro (hyU | hyP)
      · rwa [mapSubUVert_of_mem_U J hU hyU] at hl_c
      · rwa [mapSubUVert_of_mem_pos J hyP] at hl_c
    · intro hnot
      have hyA : Sum.inl y ∈ subUAtts J U := hy_in.resolve_left fun h ↦ hnot (Or.inl h)
      have hy_ord := mem_subU_subset_ordVerts J hconn htwo hU hy_in
      have hy_pos : 1 ≤ J.graph.dist J.root (Sum.inl y) :=
        (J.connected.reachable J.root_mem (J.ordVerts_subset hy_ord)).pos_dist_of_ne
          (Ne.symm ((mem_ordVerts_iff J).mp hy_ord).2.1)
      have hne2 : ¬ 2 ≤ J.graph.dist J.root (Sum.inl y) := fun h2 ↦
        hnot (Or.inr (mem_subUPosAtts_iff.mpr ⟨hyA, h2⟩))
      have hy0 : Sum.inl y ∈ subUZeroAtts J U := mem_subUZeroAtts_iff.mpr ⟨hyA, by omega⟩
      rwa [mapSubUVert_of_mem_zero J hy0] at hl_c

variable {α β : Type*}

private lemma subU_retEdges_of_not_mem_subA (J : ArmedRootedGraph α β)
    {e : β ⊕ ℕ} (he : e ∈ E(J.graph)) (hne : e ∉ E(subA J)) :
    ∃ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (_ : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      e ∈ subURetainedEdges J U := by
  obtain ⟨x, y, hl⟩ := J.graph.exists_isLink_of_mem_edgeSet he
  have hnot : x ∉ V(subA J) ∨ y ∉ V(subA J) := by
    by_contra hall; push Not at hall
    exact hne ((subA_edgeSet J).symm ▸ ⟨x, y, hl, hall.1, hall.2⟩)
  have hx_or_y : ∀ z w, J.graph.IsLink e z w → z ∉ V(subA J) →
      ∃ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
        (_ : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
        e ∈ subURetainedEdges J U := fun z w hzw hzA ↦ by
    have hzD : z ∈ V(J.graph.deleteVerts V(subA J)) := by
      simp [Graph.vertexSet_deleteVerts, hzw.left_mem, hzA]
    let C := (J.graph.deleteVerts V(subA J)).connectedComponentOf z hzD
    exact ⟨C.1, C.2, mem_subURetainedEdges_iff.mpr
      ⟨he, z, Graph.mem_vertexSet_connectedComponentOf_self hzD, w, hzw⟩⟩
  rcases hnot with hxA | hyA
  · exact hx_or_y x y hl hxA
  · exact hx_or_y y x hl.symm hyA

lemma mem_subUPosAtts_of_not_zero (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {z : α ⊕ ℕ} (hz : z ∈ V(U) ∨ z ∈ subUAtts J U) (hnz : z ∉ subUZeroAtts J U) :
    z ∈ V(U) ∪ subUPosAtts J U := by
  rcases hz with hzU | hzA
  · exact Or.inl hzU
  · have hz_ord := mem_subU_subset_ordVerts J hconn htwo hU (Or.inr hzA)
    have hpos := (J.connected.reachable J.root_mem (J.ordVerts_subset hz_ord)).pos_dist_of_ne
      (Ne.symm ((mem_ordVerts_iff J).mp hz_ord).2.1)
    have hne1 : J.graph.dist J.root z ≠ 1 := fun h ↦ hnz (mem_subUZeroAtts_iff.mpr ⟨hzA, h⟩)
    exact Or.inr (mem_subUPosAtts_iff.mpr ⟨hzA, by omega⟩)

private lemma mapSubUVert_ne_of_isLink (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {e : β ⊕ ℕ} (he : e ∈ subURetainedEdges J U) {a b : α ⊕ ℕ} (hl : J.graph.IsLink e a b) :
    mapSubUVert J U a ≠ mapSubUVert J U b := fun heq ↦ by
  have : J.graph.Loopless := J.loopless
  obtain ⟨_, x, hxU, y, hl_xy⟩ := mem_subURetainedEdges_iff.mp he
  have hy_or := (subU_edges_ordEdges J hconn htwo hU hl_xy hxU).2
  have ha_or : a ∈ V(U) ∨ a ∈ subUAtts J U := by
    rcases hl.eq_and_eq_or_eq_and_eq hl_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hxU
    · exact hy_or
  have hb_or : b ∈ V(U) ∨ b ∈ subUAtts J U := by
    rcases hl.eq_and_eq_or_eq_and_eq hl_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hy_or
    · exact Or.inl hxU
  have h1 : ∀ z, (z ∈ V(U) ∨ z ∈ subUAtts J U) →
      mapSubUVert J U z = subURoot J → z ∈ subUZeroAtts J U := fun z hz heq' ↦ by
    by_contra hnz; rw [mapSubUVert_of_notMem_zero J hnz] at heq'
    exact subUChild_ordVert_ne_subURoot J hconn htwo hU false
      (mem_subUPosAtts_of_not_zero J hconn htwo hU hz hnz) heq'
  by_cases ha0 : a ∈ subUZeroAtts J U <;> by_cases hb0 : b ∈ subUZeroAtts J U
  · rcases hl.eq_and_eq_or_eq_and_eq hl_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact notMem_subA_of_mem_subU hU hxU (subUAtts_mem_subA (subUZeroAtts_mem_att ha0))
    · exact notMem_subA_of_mem_subU hU hxU (subUAtts_mem_subA (subUZeroAtts_mem_att hb0))
  · rw [mapSubUVert_of_mem_zero J ha0] at heq; exact hb0 (h1 b hb_or heq.symm)
  · rw [mapSubUVert_of_mem_zero J hb0] at heq; exact ha0 (h1 a ha_or heq)
  · rw [mapSubUVert_of_notMem_zero J ha0, mapSubUVert_of_notMem_zero J hb0] at heq
    exact hl.ne heq

private lemma retainedEdge_mem_subUChild (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (rule2 : Bool) {e : β ⊕ ℕ} (he : e ∈ subURetainedEdges J U) :
    e ∈ E((subUChild J hconn htwo hU rule2).graph) := by
  have hex := (mem_subURetainedEdges_iff.mp he).2
  have he₀_ex := J.ordEdges_eq_inl
    (subU_edges_ordEdges J hconn htwo hU hex.choose_spec.2.choose_spec hex.choose_spec.1).1
  rw [he₀_ex.choose_spec]
  exact (inl_mem_edgeSet_subUChild_iff J hconn htwo hU rule2 he₀_ex.choose).mpr
    (he₀_ex.choose_spec ▸ he)

private noncomputable def subUEdgeHead (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {rule2 : Bool} (oU : (subUChild J hconn htwo hU rule2).graph.Orientation)
    (e : β ⊕ ℕ) (he : e ∈ subURetainedEdges J U) : α ⊕ ℕ := by
  classical
  have hex := (mem_subURetainedEdges_iff.mp he).2
  have heC := retainedEdge_mem_subUChild J hconn htwo hU rule2 he
  exact if (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = hex.choose then hex.choose
    else hex.choose_spec.2.choose

private lemma subUEdgeHead_congr (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (ruleFor : Graph (α ⊕ ℕ) (β ⊕ ℕ) → Bool)
    (oU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      (subUChild J hconn htwo hU (ruleFor U)).graph.Orientation)
    {U₁ U₂ : Graph (α ⊕ ℕ) (β ⊕ ℕ)}
    (hU₁ : U₁.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hU₂ : U₂.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    (hEq : U₁ = U₂) (e : β ⊕ ℕ) (he₁ : e ∈ subURetainedEdges J U₁)
    (he₂ : e ∈ subURetainedEdges J U₂) :
    subUEdgeHead J hconn htwo hU₁ (oU U₁ hU₁) e he₁ =
      subUEdgeHead J hconn htwo hU₂ (oU U₂ hU₂) e he₂ := by
  subst hEq; rfl

private lemma subUEdgeHead_spec (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {rule2 : Bool} (oU : (subUChild J hconn htwo hU rule2).graph.Orientation)
    (e : β ⊕ ℕ) (he : e ∈ subURetainedEdges J U) :
    J.graph.Inc e (subUEdgeHead J hconn htwo hU oU e he) ∧
    ∀ a b, J.graph.IsLink e a b →
      (subUEdgeHead J hconn htwo hU oU e he = b ↔
        (oU.head ⟨e, retainedEdge_mem_subUChild J hconn htwo hU rule2 he⟩ : α ⊕ ℕ) =
          mapSubUVert J U b) := by
  classical
  have hex := (mem_subURetainedEdges_iff.mp he).2
  set x := hex.choose; have hxU : x ∈ V(U) := hex.choose_spec.1
  set y := hex.choose_spec.2.choose
  have hl : J.graph.IsLink e x y := hex.choose_spec.2.choose_spec
  set heC := retainedEdge_mem_subUChild J hconn htwo hU rule2 he
  obtain ⟨e₀, he₀⟩ := J.ordEdges_eq_inl (subU_edges_ordEdges J hconn htwo hU hl hxU).1
  have hlC : (subUChild J hconn htwo hU rule2).graph.IsLink e x (mapSubUVert J U y) := by
    have he_r : Sum.inl e₀ ∈ subURetainedEdges J U := by rw [← he₀]; exact he
    have hl_r : J.graph.IsLink (Sum.inl e₀) x y := by rw [← he₀]; exact hl
    have h1 := subUChild_isLink_inl_of_retained J hconn htwo hU rule2 he_r hl_r
    rwa [← he₀, mapSubUVert_of_mem_U J hU hxU] at h1
  have hneC : x ≠ mapSubUVert J U y := by
    have hneq := mapSubUVert_ne_of_isLink J hconn htwo hU he hl
    rwa [mapSubUVert_of_mem_U J hU hxU] at hneq
  have hdef : subUEdgeHead J hconn htwo hU oU e he =
      if (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = x then x else y := rfl
  have hinc : J.graph.Inc e (subUEdgeHead J hconn htwo hU oU e he) := by
    rw [hdef]; split_ifs
    · exact hl.inc_left
    · exact hl.inc_right
  refine ⟨hinc, fun a b hab ↦ ?_⟩
  have ho_lk := oU.isLink ⟨e, heC⟩
  have ho_cases : (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = x ∨
      (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U y :=
    (hlC.eq_and_eq_or_eq_and_eq ho_lk).elim (fun ⟨_, h⟩ ↦ Or.inr h.symm)
      (fun ⟨h, _⟩ ↦ Or.inl h.symm)
  rw [hdef]; split_ifs with hhead
  · rcases hab.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨fun h ↦ (hl.ne h).elim, fun h ↦ ?_⟩
      exfalso; rw [hhead] at h; exact hneC h
    · exact ⟨fun _ ↦ by rw [hhead, mapSubUVert_of_mem_U J hU hxU], fun _ ↦ rfl⟩
  · have hhead_y : (oU.head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U y := ho_cases.resolve_left hhead
    rcases hab.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ ↦ hhead_y, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ (hl.ne h.symm).elim, fun h ↦ ?_⟩
      exfalso; rw [hhead_y, mapSubUVert_of_mem_U J hU hxU] at h; exact hneC h.symm

/-- Glue `oA : (subA J).Orientation` and child orientations `oU` of `subUChild` for every
component `U` of `J.graph - V(subA J)` into a global orientation of `J.graph`. -/
noncomputable def subU_glueOrientation (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (ruleFor : Graph (α ⊕ ℕ) (β ⊕ ℕ) → Bool)
    (oA : (subA J).Orientation)
    (oU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      (subUChild J hconn htwo hU (ruleFor U)).graph.Orientation) :
    J.graph.Orientation := by
  classical
  refine Graph.Orientation.ofHead (fun e ↦
    if heA : e.1 ∈ E(subA J) then
      ⟨(oA.head ⟨e.1, heA⟩).1, (subA_le J).vertexSet_mono (oA.head ⟨e.1, heA⟩).2⟩
    else
      let hex := subU_retEdges_of_not_mem_subA J e.2 heA
      ⟨subUEdgeHead J hconn htwo hex.choose_spec.choose
        (oU hex.choose hex.choose_spec.choose) e.1 hex.choose_spec.choose_spec,
        (subUEdgeHead_spec J hconn htwo hex.choose_spec.choose
          (oU hex.choose hex.choose_spec.choose) e.1 hex.choose_spec.choose_spec).1.vertex_mem⟩)
    fun e ↦ ?_
  split_ifs with heA
  · exact (oA.head_inc ⟨e.1, heA⟩).mono (subA_le J)
  · let hex := subU_retEdges_of_not_mem_subA J e.2 heA
    exact (subUEdgeHead_spec J hconn htwo hex.choose_spec.choose
      (oU hex.choose hex.choose_spec.choose) e.1 hex.choose_spec.choose_spec).1

lemma subU_glueOrientation_restrict_subA (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (ruleFor : Graph (α ⊕ ℕ) (β ⊕ ℕ) → Bool) (oA : (subA J).Orientation)
    (oU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      (subUChild J hconn htwo hU (ruleFor U)).graph.Orientation) :
    (subU_glueOrientation J hconn htwo ruleFor oA oU).restrict (subA_le J) = oA := by
  classical apply Graph.Orientation.ext_of_head; intro e; apply Subtype.ext
  rw [Graph.Orientation.coe_restrict_head]; simp [subU_glueOrientation, e.2]

theorem subU_glueOrientation_agrees_comp (J : ArmedRootedGraph α β)
    (hconn : (J.graph.deleteVerts {J.root}).Connected)
    (htwo : ∃ v₁ ∈ rootNeighbors J, ∃ v₂ ∈ rootNeighbors J, v₁ ≠ v₂)
    (ruleFor : Graph (α ⊕ ℕ) (β ⊕ ℕ) → Bool) (oA : (subA J).Orientation)
    (oU : ∀ (U : Graph (α ⊕ ℕ) (β ⊕ ℕ))
      (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J))),
      (subUChild J hconn htwo hU (ruleFor U)).graph.Orientation)
    {U : Graph (α ⊕ ℕ) (β ⊕ ℕ)} (hU : U.IsConnectedComponentOf (J.graph.deleteVerts V(subA J)))
    {e : β ⊕ ℕ} (he : e ∈ subURetainedEdges J U) (heJ : e ∈ E(J.graph))
    (heC : e ∈ E((subUChild J hconn htwo hU (ruleFor U)).graph))
    {a b : α ⊕ ℕ} (hl : J.graph.IsLink e a b) :
    (((subU_glueOrientation J hconn htwo ruleFor oA oU).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a ∧
     ((subU_glueOrientation J hconn htwo ruleFor oA oU).head ⟨e, heJ⟩ : α ⊕ ℕ) = b) ↔
    (((oU U hU).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a ∧
     ((oU U hU).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b) := by
  classical
  have hnotA : e ∉ E(subA J) := subURetainedEdges_notMem_subA J hU he
  have hhead :
      ((subU_glueOrientation J hconn htwo ruleFor oA oU).head ⟨e, heJ⟩ : α ⊕ ℕ) = b ↔
      ((oU U hU).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b := by
    simp only [subU_glueOrientation, Graph.Orientation.ofHead_head,
      dite_eq_right_of_eq_false (eq_false hnotA)]
    generalize_proofs hex
    have hU_eq : hex.choose = U := by_contra fun hne ↦
      Set.disjoint_left.mp (subURetainedEdges_disjoint_of_ne J hconn htwo hex.choose_spec.choose hU
        hne) hex.choose_spec.choose_spec he
    rw [subUEdgeHead_congr J hconn htwo ruleFor oU hex.choose_spec.choose hU hU_eq e _ he]
    exact (subUEdgeHead_spec J hconn htwo hU (oU U hU) e he).2 a b hl
  have hex_r := (mem_subURetainedEdges_iff.mp he).2
  obtain ⟨e₀, he₀⟩ := J.ordEdges_eq_inl
    (subU_edges_ordEdges J hconn htwo hU hex_r.choose_spec.2.choose_spec hex_r.choose_spec.1).1
  have hlC : (subUChild J hconn htwo hU (ruleFor U)).graph.IsLink e
      (mapSubUVert J U a) (mapSubUVert J U b) := by
    have he_r : Sum.inl e₀ ∈ subURetainedEdges J U := by rw [← he₀]; exact he
    have hl_r : J.graph.IsLink (Sum.inl e₀) a b := by rw [← he₀]; exact hl
    have h1 := subUChild_isLink_inl_of_retained J hconn htwo hU (ruleFor U) he_r hl_r
    rwa [← he₀] at h1
  have htail_of_head :
      ((subU_glueOrientation J hconn htwo ruleFor oA oU).head ⟨e, heJ⟩ : α ⊕ ℕ) = b →
      ((subU_glueOrientation J hconn htwo ruleFor oA oU).tail ⟨e, heJ⟩ : α ⊕ ℕ) = a := fun hb ↦ by
    have hlk := (subU_glueOrientation J hconn htwo ruleFor oA oU).isLink ⟨e, heJ⟩
    rw [hb] at hlk; exact hlk.left_unique hl
  have htailC_of_head :
      ((oU U hU).head ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U b →
      ((oU U hU).tail ⟨e, heC⟩ : α ⊕ ℕ) = mapSubUVert J U a := fun hb ↦ by
    have hlk := (oU U hU).isLink ⟨e, heC⟩; rw [hb] at hlk; exact hlk.left_unique hlC
  exact ⟨fun ⟨_, hh⟩ ↦ ⟨htailC_of_head (hhead.mp hh), hhead.mp hh⟩,
    fun ⟨_, hh⟩ ↦ ⟨htail_of_head (hhead.mpr hh), hhead.mpr hh⟩⟩

end AmbientAndGluing

end Papers.arxiv_2610_09648
