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
public import Papers.arxiv_2610_22190.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.EdgeConnectivity

import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.Enumerative.PerfectMatching
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Edge Connectivity Bound for GHZ Multigraphs

This module proves Theorem 8 of L. Sunil Chandran and
Rishikesh Gajjala, "Connectivity Bounds for GHZ Graphs" (arXiv:2610.22190v1): for every connected
finite loopless multigraph `G`, the matching index is at most its edge connectivity,
`G.matchingIndex ≤ paperEdgeConn G`.

## Main declarations

* `thm_edge_connectivity`: for every connected finite loopless multigraph `G : Graph V E`,
  `G.matchingIndex ≤ paperEdgeConn G`.

All proofs use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_22190

open Set Finset
open scoped Graph

universe u v

section EdgeConnectivityBound

variable {V : Type u} {E : Type v}

private noncomputable def pmEdge {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : E(G) :=
  Classical.choose (hM.existsUnique_inc v)

private theorem pmEdge_mem {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : pmEdge hM v ∈ M :=
  (Classical.choose_spec (hM.existsUnique_inc v)).1.1

private theorem pmEdge_inc {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : G.Inc (pmEdge hM v).1 v.1 :=
  (Classical.choose_spec (hM.existsUnique_inc v)).1.2

private theorem pmEdge_unique {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    {e : E(G)} {v : V(G)} (he : e ∈ M) (hev : G.Inc e.1 v.1) : e = pmEdge hM v :=
  (hM.existsUnique_inc v).unique ⟨he, hev⟩ (Classical.choose_spec (hM.existsUnique_inc v)).1

private noncomputable def pmPartner {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) : Equiv.Perm V(G) :=
  let f : V(G) → V(G) :=
    fun v ↦ ⟨(pmEdge_inc hM v).other, (pmEdge_inc hM v).inc_other.vertex_mem⟩
  have hf : Function.Involutive f := fun v ↦ Subtype.ext <| by
    have hl := (pmEdge_inc hM v).isLink_other
    have hl2 : G.IsLink (pmEdge hM v).1 (f v).1 (f (f v)).1 := by
      rw [pmEdge_unique hM (pmEdge_mem hM v) (v := f v) hl.inc_right]
      exact (pmEdge_inc hM (f v)).isLink_other
    exact hl2.right_unique hl.symm
  Equiv.mk f f hf hf

private theorem pmPartner_isLink {G : Graph V E} {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (v : V(G)) : G.IsLink (pmEdge hM v).1 v.1 (pmPartner hM v).1 :=
  (pmEdge_inc hM v).isLink_other

private theorem pmPartner_ne {G : Graph V E} [G.Loopless] {M : Set E(G)}
    (hM : G.IsPerfectMatching M) (v : V(G)) : pmPartner hM v ≠ v :=
  fun h ↦ G.not_isLoopAt _ _ (h ▸ pmPartner_isLink hM v)

private theorem pmPartner_eq_of_isLink {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) {e : E(G)} {u v : V(G)} (he : e ∈ M)
    (huv : G.IsLink e.1 u.1 v.1) : pmPartner hM u = v := by
  have hl := pmPartner_isLink hM u
  rw [← pmEdge_unique hM he huv.inc_left] at hl
  exact Subtype.ext (hl.right_unique huv)

private theorem pmEdge_eq_of_isLink {G : Graph V E} {M : Set E(G)}
    (hM : G.IsPerfectMatching M) {e : E(G)} {u v : V(G)} (he : e ∈ M)
    (huv : G.IsLink e.1 u.1 v.1) : pmEdge hM u = e :=
  (pmEdge_unique hM he huv.inc_left).symm

private theorem two_le_ncard_of_isPerfectMatching (G : Graph V E) [G.Loopless]
    [Finite V(G)] (hne : V(G).Nonempty) {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    2 ≤ V(G).ncard := by
  obtain ⟨v, hv⟩ := hne
  have hne_partner : (pmPartner hM ⟨v, hv⟩).1 ≠ v :=
    fun h ↦ pmPartner_ne hM ⟨v, hv⟩ (Subtype.ext h)
  have hsub : ({v, (pmPartner hM ⟨v, hv⟩).1} : Set V) ⊆ V(G) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hv
    · exact (pmPartner hM ⟨v, hv⟩).2
  rw [← Set.ncard_pair hne_partner.symm]
  exact Set.ncard_le_ncard hsub (Set.toFinite V(G))

private theorem one_le_paperEdgeConn_of_connected_of_isPerfectMatching (G : Graph V E)
    [G.Loopless] [Finite V(G)] [Finite E(G)] (hconn : G.Connected)
    {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    1 ≤ paperEdgeConn G := by
  have h2 : 2 ≤ V(G).ncard := two_le_ncard_of_isPerfectMatching G hconn.nonempty hM
  have hns : ¬ V(G).Subsingleton := fun hsub ↦ by
    have := (Set.ncard_le_one_iff_subsingleton (s := V(G))).2 hsub
    omega
  have h1 : (1 : ℕ∞) ≤ G.edgeConnectivity :=
    (G.isEdgeConnected_iff_le_edgeConnectivity 1).1
      (Graph.isEdgeConnected_one.2 fun _ hx _ hy ↦ hconn.reachable hx hy)
  rw [← coe_paperEdgeConn_eq_edgeConnectivity G hconn hns] at h1
  exact Nat.cast_le.1 h1

private theorem paperEdgeConn_mono {G H : Graph V E} [Finite E(H)]
    (hGH : G ≤ H) (hV : V(G) = V(H)) (hconn : G.Connected) (hns : ¬ V(G).Subsingleton) :
    paperEdgeConn G ≤ paperEdgeConn H := by
  have : Finite E(G) := ((Set.toFinite E(H)).subset hGH.edgeSet_mono).to_subtype
  have hconnH : H.Connected := Graph.connected_iff_forall_reachable.2
    ⟨hV ▸ hconn.nonempty, fun x y hx hy ↦ (hconn.reachable (hV ▸ hx) (hV ▸ hy)).mono hGH⟩
  have hnsH : ¬ V(H).Subsingleton := hV ▸ hns
  have hle : G.edgeConnectivity ≤ H.edgeConnectivity :=
    ENat.forall_natCast_le_iff_le.1 fun k hk ↦
      (H.isEdgeConnected_iff_le_edgeConnectivity k).1
        (((G.isEdgeConnected_iff_le_edgeConnectivity k).2 hk).mono hGH hV)
  rw [← coe_paperEdgeConn_eq_edgeConnectivity G hconn hns,
    ← coe_paperEdgeConn_eq_edgeConnectivity H hconnH hnsH, Nat.cast_le] at hle
  exact hle

private theorem exists_cut_of_paperEdgeConn {G : Graph V E} [Finite E(G)]
    (hconn : G.Connected) (hns : ¬ V(G).Subsingleton) :
    ∃ S : Set V, S ⊆ V(G) ∧ S.Nonempty ∧ (V(G) \ S).Nonempty ∧
      (G.edgeCut S).ncard ≤ paperEdgeConn G := by
  set k := paperEdgeConn G
  have hnot : ¬ G.IsEdgeConnected (k + 1) := by
    rw [G.isEdgeConnected_iff_le_edgeConnectivity,
      ← coe_paperEdgeConn_eq_edgeConnectivity G hconn hns, Nat.cast_le]
    omega
  rw [G.isEdgeConnected_iff_forall_connected hconn.nonempty] at hnot
  push Not at hnot
  obtain ⟨F, hFk, hdisc⟩ := hnot
  have hFfin : F.Finite := Set.encard_lt_top_iff.1 (hFk.trans (WithTop.coe_lt_top _))
  have hFncard : F.ncard ≤ k := by
    have hlt : (F.ncard : ℕ∞) < (k + 1 : ℕ) := by simpa [hFfin.cast_ncard_eq] using hFk
    exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 hlt)
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  have hv₀' : v₀ ∈ V(G.deleteEdges F) := hv₀
  let C := (G.deleteEdges F).connectedComponentOf v₀ hv₀'
  let S : Set V := V(C.1)
  have hSV : S ⊆ V(G) := C.property.le.vertexSet_mono
  have hSne : S.Nonempty := C.property.nonempty
  have hS'ne : (V(G) \ S).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hVG : V(C.1) = V(G.deleteEdges F) := Set.Subset.antisymm hSV hemp
    have hCeq : C.1 = G.deleteEdges F := C.property.isInducedSubgraph.ext_of_vertexSet hVG
    exact hdisc (hCeq ▸ C.property.connected)
  have hSeq : S = {y | (G.deleteEdges F).Reachable v₀ y} := by
    ext y
    exact (G.deleteEdges F).mem_vertexSet_connectedComponentOf_iff hv₀'
  have hcut_sub : G.edgeCut S ⊆ F := by
    rw [hSeq]
    exact G.edgeCut_setOf_reachable_deleteEdges_subset F v₀
  exact ⟨S, hSV, hSne, hS'ne, (Set.ncard_le_ncard hcut_sub hFfin).trans hFncard⟩

private theorem exists_cut_edge_of_odd_ncard {G : Graph V E} [G.Loopless] [Finite V(G)]
    {S : Set V} (hSV : S ⊆ V(G)) (hSodd : Odd S.ncard)
    {M : Set E(G)} (hM : G.IsPerfectMatching M) :
    ∃ e ∈ M, e.1 ∈ G.edgeCut S := by
  by_contra hno
  push Not at hno
  have hmaps : ∀ x : V(G), x.1 ∈ S → (pmPartner hM x).1 ∈ S := by
    intro x hxS
    by_contra hx'S
    have hl : G.IsLink (pmEdge hM x).1 x.1 (pmPartner hM x).1 := pmPartner_isLink hM x
    exact hno (pmEdge hM x) (pmEdge_mem hM x) (hl.mem_edgeCut_iff.2 (Or.inl ⟨hxS, hx'S⟩))
  classical
  cases nonempty_fintype V(G)
  let Sfin : Finset V(G) := Finset.univ.filter (fun x : V(G) ↦ x.1 ∈ S)
  have hSfin_maps : ∀ x ∈ Sfin, pmPartner hM x ∈ Sfin := fun x hx ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hmaps x (Finset.mem_filter.1 hx).2⟩
  have hpm : TauCeti.IsPerfectMatching (pmPartner hM) :=
    TauCeti.isPerfectMatching_iff.2 ⟨(pmPartner hM).left_inv, pmPartner_ne hM⟩
  have heven_fin : Even Sfin.card := hpm.even_card_of_mapsTo hSfin_maps
  have hcoe : (Subtype.val '' (Sfin : Set V(G))) = S := by
    ext x
    simp only [Sfin, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSV hx, hx⟩⟩
  have heven : Even S.ncard := by
    rw [← hcoe, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    exact heven_fin
  exact (Nat.not_even_iff_odd.2 hSodd) heven

private theorem two_le_ncard_cut_of_even_ncard {G : Graph V E} [G.Loopless] [Finite V(G)]
    [Finite E(G)] {S : Set V} (hSV : S ⊆ V(G)) (hSeven : Even S.ncard)
    {M : Set E(G)} (hM : G.IsPerfectMatching M)
    (hne : ∃ e ∈ M, e.1 ∈ G.edgeCut S) :
    2 ≤ {e ∈ M | e.1 ∈ G.edgeCut S}.ncard := by
  classical
  cases nonempty_fintype V(G)
  let C : Set E(G) := {e ∈ M | e.1 ∈ G.edgeCut S}
  let f : C → V(G) := fun e ↦
    let hlink := (G.mem_edgeCut_iff.1 e.2.2)
    ⟨Classical.choose hlink, (Classical.choose_spec (Classical.choose_spec hlink)).1.left_mem⟩
  have hf_mem : ∀ e : C, (f e).1 ∈ S := fun e ↦
    (Classical.choose_spec (Classical.choose_spec (G.mem_edgeCut_iff.1 e.2.2))).2.1
  have hf_partner_notMem : ∀ e : C, (pmPartner hM (f e)).1 ∉ S := by
    intro e
    set v := Classical.choose (Classical.choose_spec (G.mem_edgeCut_iff.1 e.2.2))
    have hspec := Classical.choose_spec (Classical.choose_spec (G.mem_edgeCut_iff.1 e.2.2))
    have hpart : pmPartner hM (f e) = ⟨v, hspec.1.right_mem⟩ :=
      pmPartner_eq_of_isLink hM e.2.1 hspec.1
    rw [hpart]
    exact hspec.2.2
  have hf_edge : ∀ e : C, pmEdge hM (f e) = e.1 := by
    intro e
    have hspec := Classical.choose_spec (Classical.choose_spec (G.mem_edgeCut_iff.1 e.2.2))
    exact pmEdge_eq_of_isLink hM e.2.1 (v := ⟨_, hspec.1.right_mem⟩) hspec.1
  have hf_inj : Function.Injective f := fun e₁ e₂ h ↦
    Subtype.ext <| by rw [← hf_edge e₁, ← hf_edge e₂, h]
  let SC : Set V := Subtype.val '' (Set.range f)
  have hSC_sub : SC ⊆ S := by
    rintro x ⟨v, ⟨e, rfl⟩, rfl⟩
    exact hf_mem e
  have hSC_ncard : SC.ncard = C.ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_range_of_injective hf_inj, ← Set.ncard_univ, Set.ncard_coe C]
  let Srem : Set V := S \ SC
  have hSrem_sub : Srem ⊆ V(G) := Set.sdiff_subset.trans hSV
  have hSrem_maps : ∀ x : V(G), x.1 ∈ Srem → (pmPartner hM x).1 ∈ Srem := by
    intro x ⟨hxS, hxSC⟩
    have hpx_in_S : (pmPartner hM x).1 ∈ S := by
      by_contra hpx_not
      have hl : G.IsLink (pmEdge hM x).1 x.1 (pmPartner hM x).1 := pmPartner_isLink hM x
      have heC : pmEdge hM x ∈ C :=
        ⟨pmEdge_mem hM x, hl.mem_edgeCut_iff.2 (Or.inl ⟨hxS, hpx_not⟩)⟩
      have hfx : f ⟨pmEdge hM x, heC⟩ = x := by
        have hspec := Classical.choose_spec (Classical.choose_spec (G.mem_edgeCut_iff.1 heC.2))
        rcases hl.eq_and_eq_or_eq_and_eq hspec.1 with ⟨hux, _⟩ | ⟨hvx, _⟩
        · exact Subtype.ext hux.symm
        · exact absurd hxS (hvx ▸ hspec.2.2)
      exact hxSC ⟨x, ⟨⟨pmEdge hM x, heC⟩, hfx⟩, rfl⟩
    refine ⟨hpx_in_S, ?_⟩
    rintro ⟨y, ⟨e, rfl⟩, hy⟩
    have hfe : f e = pmPartner hM x := Subtype.ext hy
    have hxx : x = pmPartner hM (f e) := by
      rw [hfe]
      exact ((pmPartner hM).left_inv x).symm
    exact hf_partner_notMem e (hxx ▸ hxS)
  let SremFin : Finset V(G) := Finset.univ.filter (fun x : V(G) ↦ x.1 ∈ Srem)
  have hSremFin_maps : ∀ x ∈ SremFin, pmPartner hM x ∈ SremFin := fun x hx ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hSrem_maps x (Finset.mem_filter.1 hx).2⟩
  have hpm : TauCeti.IsPerfectMatching (pmPartner hM) :=
    TauCeti.isPerfectMatching_iff.2 ⟨(pmPartner hM).left_inv, pmPartner_ne hM⟩
  have heven_rem : Even Srem.ncard := by
    have hcoe : (Subtype.val '' (SremFin : Set V(G))) = Srem := by
      ext x
      simp only [SremFin, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSrem_sub hx, hx⟩⟩
    rw [← hcoe, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    exact hpm.even_card_of_mapsTo hSremFin_maps
  have hSfin : S.Finite := (Set.toFinite V(G)).subset hSV
  have hadd : Srem.ncard + SC.ncard = S.ncard :=
    Set.ncard_sdiff_add_ncard_of_subset hSC_sub hSfin
  have heven_C : Even C.ncard := by
    rw [← hSC_ncard]
    rw [← hadd] at hSeven
    exact (Nat.even_add.1 hSeven).1 heven_rem
  have hpos : 0 < C.ncard :=
    (Set.ncard_pos ((Set.toFinite M).subset (t := C) (fun _ h ↦ h.1))).2 hne
  obtain ⟨m, hm⟩ := heven_C
  change 2 ≤ C.ncard
  omega

private theorem inducedColoringWeight_mul_of_no_cut_pm {G : Graph V E} [Finite E(G)]
    (c : E → ℕ) (w : E → ℂ) {S : Set V} (hSV : S ⊆ V(G)) {i : ℕ}
    (hno : ∀ M ∈ G.matchingsOfColoring c (fun _ ↦ i), ∀ e ∈ M, e.1 ∉ G.edgeCut S) :
    inducedColoringWeight G c w S i * inducedColoringWeight G c w (V(G) \ S) i =
      G.coloringWeight c w (fun _ ↦ i) := by
  classical
  have := finite_edgeSet_induce G S
  have := finite_edgeSet_induce G (V(G) \ S)
  let S' := V(G) \ S
  have hdisj : Disjoint S S' := disjoint_sdiff_self_right
  have hU : S ∪ S' = V(G) := Set.union_sdiff_cancel hSV
  have hS'V : S' ⊆ V(G) := Set.sdiff_subset
  let ιA := Set.inclusion (G.induce_le hSV).edgeSet_mono
  let ιB := Set.inclusion (G.induce_le hS'V).edgeSet_mono
  have hdisjE : ∀ (eA : E(G.induce S)) (eB : E(G.induce S')), ιA eA ≠ ιB eB := by
    intro eA eB h
    obtain ⟨x, _, hxy, hxS, _⟩ := (Graph.edgeSet_induce G S).subset eA.2
    obtain ⟨x', y', hxy', hx'S', hy'S'⟩ := (Graph.edgeSet_induce G S').subset eB.2
    have heq : eA.1 = eB.1 := congrArg Subtype.val h
    rcases (heq ▸ hxy).left_eq_or_eq hxy' with rfl | rfl
    exacts [hdisj.notMem_of_mem_left hxS hx'S', hdisj.notMem_of_mem_left hxS hy'S']
  rw [inducedColoringWeight_def, inducedColoringWeight_def,
    Graph.coloringWeight_def, Graph.coloringWeight_def, Graph.coloringWeight_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ (ιA '' p.1) ∪ (ιB '' p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨M₁, M₂⟩ hp
    obtain ⟨hM₁, hM₂⟩ := Finset.mem_product.1 hp
    rw [Set.Finite.mem_toFinset] at hM₁ hM₂ ⊢
    rw [Graph.mem_matchingsOfColoring_iff] at hM₁ hM₂ ⊢
    have hI₁ : G.IsMatching (ιA '' M₁) :=
      (Graph.isPerfectMatching_def.1 hM₁.1).1.image_inclusion (G.induce_le hSV)
    have hI₂ : G.IsMatching (ιB '' M₂) :=
      (Graph.isPerfectMatching_def.1 hM₂.1).1.image_inclusion (G.induce_le hS'V)
    have hsupp : Disjoint (G.matchingSupport (ιA '' M₁)) (G.matchingSupport (ιB '' M₂)) := by
      refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
      obtain ⟨_, ⟨e₁, -, rfl⟩, ⟨y₁, h₁⟩⟩ := Graph.mem_matchingSupport.1 hx₁
      obtain ⟨_, ⟨e₂, -, rfl⟩, ⟨y₂, h₂⟩⟩ := Graph.mem_matchingSupport.1 hx₂
      obtain ⟨a₁, b₁, hab₁, ha₁, hb₁⟩ := (Graph.edgeSet_induce G S).subset e₁.2
      obtain ⟨a₂, b₂, hab₂, ha₂, hb₂⟩ := (Graph.edgeSet_induce G S').subset e₂.2
      have hxA : x ∈ S := (h₁.left_eq_or_eq hab₁).elim (· ▸ ha₁) (· ▸ hb₁)
      have hxB : x ∈ S' := (h₂.left_eq_or_eq hab₂).elim (· ▸ ha₂) (· ▸ hb₂)
      exact hdisj.notMem_of_mem_left hxA hxB
    have hM_union : G.IsMatching ((ιA '' M₁) ∪ (ιB '' M₂)) := by
      rw [Graph.isMatching_def] at hI₁ hI₂ ⊢
      refine ⟨fun e he x hx ↦ he.elim (fun h ↦ hI₁.1 e h x hx) (fun h ↦ hI₂.1 e h x hx),
        fun e he f hf hef x ⟨hex, hfx⟩ ↦ ?_⟩
      rcases he with he | he <;> rcases hf with hf | hf
      exacts [hI₁.2 e he f hf hef x ⟨hex, hfx⟩,
        hsupp.notMem_of_mem_left (Graph.mem_matchingSupport.2 ⟨_, he, hex⟩)
          (Graph.mem_matchingSupport.2 ⟨_, hf, hfx⟩),
        hsupp.notMem_of_mem_right (Graph.mem_matchingSupport.2 ⟨_, he, hex⟩)
          (Graph.mem_matchingSupport.2 ⟨_, hf, hfx⟩),
        hI₂.2 e he f hf hef x ⟨hex, hfx⟩]
    have hcov (v : V(G)) : ∃ e ∈ (ιA '' M₁) ∪ (ιB '' M₂), G.Inc e.1 v.1 ∧ c e.1 = i := by
      have hvU : v.1 ∈ S ∪ S' := by rw [hU]; exact v.2
      rcases hvU with hvA | hvB
      · obtain ⟨e, he, ⟨y, hy⟩, hce⟩ := hM₁.2 ⟨v.1, hvA⟩
        exact ⟨ιA e, Or.inl ⟨e, he, rfl⟩, ⟨y, hy.1⟩, hce⟩
      · obtain ⟨e, he, ⟨y, hy⟩, hce⟩ := hM₂.2 ⟨v.1, hvB⟩
        exact ⟨ιB e, Or.inr ⟨e, he, rfl⟩, ⟨y, hy.1⟩, hce⟩
    exact ⟨Graph.isPerfectMatching_def.2 ⟨hM_union, fun v ↦
      let ⟨e, he, hev, _⟩ := hcov v; ⟨e, he, hev⟩⟩, hcov⟩
  · rintro ⟨M₁, M₂⟩ _ ⟨N₁, N₂⟩ _ heq
    have h1 : M₁ = N₁ := by
      ext e
      have : ιA e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιA e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
      simp only [Set.mem_union, Set.mem_image] at this
      constructor
      · intro heM₁
        rcases this.1 (Or.inl ⟨e, heM₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
        · exact Set.inclusion_injective _ heq' ▸ he'
        · exact absurd heq'.symm (hdisjE e e')
      · intro heN₁
        rcases this.2 (Or.inl ⟨e, heN₁, rfl⟩) with ⟨e', he', heq'⟩ | ⟨e', -, heq'⟩
        · exact Set.inclusion_injective _ heq' ▸ he'
        · exact absurd heq'.symm (hdisjE e e')
    have h2 : M₂ = N₂ := by
      ext e
      have : ιB e ∈ (ιA '' M₁) ∪ (ιB '' M₂) ↔ ιB e ∈ (ιA '' N₁) ∪ (ιB '' N₂) := by rw [heq]
      simp only [Set.mem_union, Set.mem_image] at this
      constructor
      · intro heM₂
        rcases this.1 (Or.inr ⟨e, heM₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
        · exact absurd heq' (hdisjE e' e)
        · exact Set.inclusion_injective _ heq' ▸ he'
      · intro heN₂
        rcases this.2 (Or.inr ⟨e, heN₂, rfl⟩) with ⟨e', -, heq'⟩ | ⟨e', he', heq'⟩
        · exact absurd heq' (hdisjE e' e)
        · exact Set.inclusion_injective _ heq' ▸ he'
    exact Prod.ext h1 h2
  · intro M hM
    rw [Set.Finite.mem_toFinset] at hM
    have hM' := (G.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
    have hmatch := (Graph.isPerfectMatching_def.1 hM'.1).1
    let M₁ : Set E(G.induce S) := {e | ιA e ∈ M}
    let M₂ : Set E(G.induce S') := {e | ιB e ∈ M}
    have hedge_split {e : E(G)} (heM : e ∈ M) :
        e.1 ∈ E(G.induce S) ∨ e.1 ∈ E(G.induce S') := by
      obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
      have hxV : x ∈ V(G) := hxy.left_mem
      have hyV : y ∈ V(G) := hxy.right_mem
      have hnotcut : e.1 ∉ G.edgeCut S := hno M hM e heM
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · exact Or.inl ((Graph.edgeSet_induce G S).symm ▸ ⟨x, y, hxy, hxS, hyS⟩)
      · exact absurd (hxy.mem_edgeCut_iff.2 (Or.inl ⟨hxS, hyS⟩)) hnotcut
      · exact absurd (hxy.mem_edgeCut_iff.2 (Or.inr ⟨hyS, hxS⟩)) hnotcut
      · exact Or.inr ((Graph.edgeSet_induce G S').symm ▸ ⟨x, y, hxy, ⟨hxV, hxS⟩, ⟨hyV, hyS⟩⟩)
    have hM₁_mem : M₁ ∈ (G.induce S).matchingsOfColoring c (fun _ ↦ i) := by
      have hcov₁ (v : V(G.induce S)) : ∃ e ∈ M₁, (G.induce S).Inc e.1 v.1 ∧ c e.1 = i := by
        obtain ⟨e, heM, ⟨y, hy⟩, hce⟩ := hM'.2 ⟨v.1, hSV v.2⟩
        rcases hedge_split heM with heA | heB
        · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce G S).subset heA
          have hyA : y ∈ S := (hy.symm.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
          exact ⟨⟨e.1, heA⟩, heM, ⟨y, hy, v.2, hyA⟩, hce⟩
        · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce G S').subset heB
          have hvB : v.1 ∈ S' := (hy.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
          exact absurd hvB (hdisj.notMem_of_mem_left v.2)
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
        let ⟨e, he, hev, _⟩ := hcov₁ v; ⟨e, he, hev⟩⟩, hcov₁⟩
      · intro e he x hx; exact hmatch.not_isLoopAt he x hx.1
      · intro e he f hf hef x ⟨hex, hfx⟩
        exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
          (Graph.Inc.mono (G.induce_le hSV) hex) (Graph.Inc.mono (G.induce_le hSV) hfx)))
    have hM₂_mem : M₂ ∈ (G.induce S').matchingsOfColoring c (fun _ ↦ i) := by
      have hcov₂ (v : V(G.induce S')) : ∃ e ∈ M₂, (G.induce S').Inc e.1 v.1 ∧ c e.1 = i := by
        obtain ⟨e, heM, ⟨y, hy⟩, hce⟩ := hM'.2 ⟨v.1, hS'V v.2⟩
        rcases hedge_split heM with heA | heB
        · obtain ⟨x', y', hxy', hx'A, hy'A⟩ := (Graph.edgeSet_induce G S).subset heA
          have hvA : v.1 ∈ S := (hy.left_eq_or_eq hxy').elim (· ▸ hx'A) (· ▸ hy'A)
          exact absurd v.2 (hdisj.notMem_of_mem_left hvA)
        · obtain ⟨x', y', hxy', hx'B, hy'B⟩ := (Graph.edgeSet_induce G S').subset heB
          have hyB : y ∈ S' := (hy.symm.left_eq_or_eq hxy').elim (· ▸ hx'B) (· ▸ hy'B)
          exact ⟨⟨e.1, heB⟩, heM, ⟨y, hy, v.2, hyB⟩, hce⟩
      rw [Graph.mem_matchingsOfColoring_iff]
      refine ⟨Graph.isPerfectMatching_def.2 ⟨Graph.isMatching_def.2 ⟨?_, ?_⟩, fun v ↦
        let ⟨e, he, hev, _⟩ := hcov₂ v; ⟨e, he, hev⟩⟩, hcov₂⟩
      · intro e he x hx; exact hmatch.not_isLoopAt he x hx.1
      · intro e he f hf hef x ⟨hex, hfx⟩
        exact hef (Set.inclusion_injective _ (hmatch.eq_of_inc he hf
          (Graph.Inc.mono (G.induce_le hS'V) hex) (Graph.Inc.mono (G.induce_le hS'V) hfx)))
    refine ⟨(M₁, M₂), Finset.mem_product.2
      ⟨(Set.Finite.mem_toFinset _).2 hM₁_mem, (Set.Finite.mem_toFinset _).2 hM₂_mem⟩, ?_⟩
    ext e
    refine ⟨fun h ↦ h.elim (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h') (fun ⟨_, h', hfe⟩ ↦ hfe ▸ h'),
      fun heM ↦ ?_⟩
    rcases hedge_split heM with heA | heB
    · exact Or.inl ⟨⟨e.1, heA⟩, heM, rfl⟩
    · exact Or.inr ⟨⟨e.1, heB⟩, heM, rfl⟩
  · rintro ⟨M₁, M₂⟩ _
    rw [Graph.matchingWeight_def, Graph.matchingWeight_def, Graph.matchingWeight_def]
    have hdisjFin : Disjoint ((Set.toFinite M₁).toFinset.image ιA)
        ((Set.toFinite M₂).toFinset.image ιB) := by
      refine Finset.disjoint_left.2 fun _ h₁ h₂ ↦ ?_
      obtain ⟨e₁, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨e₂, -, h⟩ := Finset.mem_image.1 h₂
      exact hdisjE e₁ e₂ h.symm
    have hfinU : (Set.toFinite ((ιA '' M₁) ∪ (ιB '' M₂))).toFinset =
        (Set.toFinite M₁).toFinset.image ιA ∪ (Set.toFinite M₂).toFinset.image ιB := by
      ext e; simp
    rw [hfinU, Finset.prod_union hdisjFin,
      Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h),
      Finset.prod_image (fun _ _ _ _ h ↦ Set.inclusion_injective _ h)]

/-- For every connected finite loopless multigraph `G`, its matching index is at most its edge
connectivity: $\mu(G) \le \lambda(G)$. -/
theorem thm_edge_connectivity (G : Graph V E) [G.Loopless] [Finite V(G)] [Finite E(G)]
    (hconn : G.Connected) :
    G.matchingIndex ≤ paperEdgeConn G := by
  classical
  by_cases hpm : ∃ M : Set E(G), G.IsPerfectMatching M
  · obtain ⟨M₀, hM₀⟩ := hpm
    have hlam0 : 1 ≤ paperEdgeConn G :=
      one_le_paperEdgeConn_of_connected_of_isPerfectMatching G hconn hM₀
    by_contra! hlt
    obtain ⟨c, w, hghz, hc⟩ := G.exists_isGhzGraph_ghzDimension_eq_matchingIndex
    let G₁ := pruneRedundantColors G c
    have hG₁_le : G₁ ≤ G := pruneRedundantColors_le G c
    have hG₁_V : V(G₁) = V(G) := vertexSet_pruneRedundantColors G c
    have hG₁_loop : G₁.Loopless := by
      dsimp only [G₁]
      rw [pruneRedundantColors_def]
      exact ⟨fun e x hx ↦ G.not_isLoopAt e x (Graph.restrict_isLoopAt.1 hx).1⟩
    have hG₁_finV : Finite V(G₁) := hG₁_V ▸ ‹Finite V(G)›
    have hG₁_finE : Finite E(G₁) := ((Set.toFinite E(G)).subset hG₁_le.edgeSet_mono).to_subtype
    have hG₁_ghz : G₁.IsGhzGraph c w := pruneRedundantColors_isGhzGraph G hghz
    have hG₁_dim : G₁.ghzDimension c = G.matchingIndex :=
      (pruneRedundantColors_ghzDimension G hghz).trans hc
    have hG₁_conn : G₁.Connected := by
      by_contra hdisc
      have hle1 := G₁.matchingIndex_le_one_of_not_connected (hG₁_V ▸ hconn.nonempty) hdisc
      have hdim_le : G₁.ghzDimension c ≤ G₁.matchingIndex :=
        G₁.ghzDimension_le_matchingIndex hG₁_ghz
      omega
    have hG₁_ns : ¬ V(G₁).Subsingleton := fun hsub ↦ by
      have h2 := two_le_ncard_of_isPerfectMatching G hconn.nonempty hM₀
      have h1 := (Set.ncard_le_one_iff_subsingleton (s := V(G))).2 (hG₁_V ▸ hsub)
      omega
    have hlam_le : paperEdgeConn G₁ ≤ paperEdgeConn G :=
      paperEdgeConn_mono hG₁_le hG₁_V hG₁_conn hG₁_ns
    obtain ⟨S, hSV, hSne, hS'ne, hcut_le⟩ := exists_cut_of_paperEdgeConn hG₁_conn hG₁_ns
    let Colors : Set ℕ := {i : ℕ | (G₁.matchingsOfColoring c (fun _ ↦ i)).Nonempty}
    have hColors_fin : Colors.Finite := by
      refine (G₁.finite_feasibleMonochromaticColorings c).image
        (fun vc ↦ vc ⟨hSne.some, hSV hSne.some_mem⟩) |>.subset ?_
      intro i hi
      refine ⟨fun _ ↦ i, ?_, rfl⟩
      exact (G₁.mem_feasibleMonochromaticColorings_iff c _).2
        ⟨hi, Graph.isMonochromaticColoring_const _ i⟩
    have hColors_ncard : Colors.ncard = G₁.ghzDimension c :=
      (G₁.ghzDimension_eq_ncard_colors c hG₁_conn.nonempty).symm
    have hColors_ge : paperEdgeConn G₁ + 1 ≤ Colors.ncard := by omega
    have hcut_fin : (G₁.edgeCut S).Finite :=
      (Set.toFinite E(G₁)).subset G₁.edgeCut_subset_edgeSet
    rcases Nat.even_or_odd S.ncard with hSeven | hSodd
    · let A : Set ℕ :=
        {i ∈ Colors | ∀ M ∈ G₁.matchingsOfColoring c (fun _ ↦ i), ∀ e ∈ M, e.1 ∉ G₁.edgeCut S}
      let B : Set ℕ := Colors \ A
      have hA_sub : A ⊆ Colors := fun _ h ↦ h.1
      have hA_fin : A.Finite := hColors_fin.subset hA_sub
      have hB_fin : B.Finite := hColors_fin.sdiff
      have hAB_sum : B.ncard + A.ncard = Colors.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset hA_sub hColors_fin
      have hB_bound : 2 * B.ncard ≤ (G₁.edgeCut S).ncard := by
        let fiber : ℕ → Set E := fun i ↦ {e ∈ G₁.edgeCut S | c e = i}
        have hfib_fin (i : ℕ) : (fiber i).Finite := hcut_fin.subset (fun (_ : E) h ↦ h.1)
        let fibFin : ℕ → Finset E := fun i ↦ (hfib_fin i).toFinset
        have hfib_disj : (hB_fin.toFinset : Set ℕ).PairwiseDisjoint fibFin := fun i _ j _ hij ↦
          Finset.disjoint_left.2 fun e hei hej ↦
            hij (((hfib_fin i).mem_toFinset.1 hei).2.symm.trans ((hfib_fin j).mem_toFinset.1 hej).2)
        have hfib_card : ∀ i ∈ B, 2 ≤ (fibFin i).card := by
          intro i ⟨hiCol, hiNotA⟩
          simp only [A, Set.mem_sep_iff, hiCol, true_and, not_forall, Classical.not_not] at hiNotA
          obtain ⟨M, hM, e₀, he₀M, he₀cut⟩ := hiNotA
          have hM_mem := (G₁.mem_matchingsOfColoring_iff c (fun _ ↦ i) M).1 hM
          have htwo := two_le_ncard_cut_of_even_ncard hSV hSeven hM_mem.1 ⟨e₀, he₀M, he₀cut⟩
          have hmaps : Set.MapsTo (Subtype.val : E(G₁) → E)
              {e ∈ M | e.1 ∈ G₁.edgeCut S} (fiber i) := by
            rintro e ⟨heM, hecut⟩
            refine ⟨hecut, ?_⟩
            obtain ⟨x, _, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet e.2
            obtain ⟨f, hfM, hfx, hfc⟩ := hM_mem.2 ⟨x, hxy.left_mem⟩
            have hef : e = f :=
              (Graph.isPerfectMatching_def.1 hM_mem.1).1.eq_of_inc heM hfM hxy.inc_left hfx
            exact (congrArg (fun g : E(G₁) ↦ c g.1) hef).trans hfc
          have hle_fib : {e ∈ M | e.1 ∈ G₁.edgeCut S}.ncard ≤ (fiber i).ncard :=
            Set.ncard_le_ncard_of_injOn Subtype.val hmaps
              Subtype.val_injective.injOn (hfib_fin i)
          rw [← Set.ncard_eq_toFinset_card (fiber i) (hfib_fin i)]
          exact htwo.trans hle_fib
        have hsum_le : ∑ _ ∈ hB_fin.toFinset, 2 ≤ ∑ i ∈ hB_fin.toFinset, (fibFin i).card :=
          Finset.sum_le_sum fun i hi ↦ hfib_card i (hB_fin.mem_toFinset.1 hi)
        rw [Finset.sum_const, smul_eq_mul, mul_comm,
          ← Set.ncard_eq_toFinset_card B hB_fin, ← Finset.card_biUnion hfib_disj] at hsum_le
        have hbi_sub : ((hB_fin.toFinset.biUnion fibFin : Finset E) : Set E) ⊆ G₁.edgeCut S := by
          intro e he
          obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 he)
          exact ((hfib_fin i).mem_toFinset.1 hei).1
        rw [← Set.ncard_coe_finset] at hsum_le
        exact hsum_le.trans (Set.ncard_le_ncard hbi_sub hcut_fin)
      have hA_le_one : A.ncard ≤ 1 := by
        by_contra! hAgt
        obtain ⟨i, j, hiA, hjA, hij⟩ := (Set.one_lt_ncard_iff hA_fin).1 hAgt
        have hi_prod :
            inducedColoringWeight G₁ c w S i * inducedColoringWeight G₁ c w (V(G₁) \ S) i = 1 := by
          rw [inducedColoringWeight_mul_of_no_cut_pm c w hSV hiA.2]
          exact hG₁_ghz.monochromatic_weight_eq_one hiA.1 (Graph.isMonochromaticColoring_const _ i)
        have hj_prod :
            inducedColoringWeight G₁ c w S j * inducedColoringWeight G₁ c w (V(G₁) \ S) j = 1 := by
          rw [inducedColoringWeight_mul_of_no_cut_pm c w hSV hjA.2]
          exact hG₁_ghz.monochromatic_weight_eq_one hjA.1 (Graph.isMonochromaticColoring_const _ j)
        have hiS : inducedColoringWeight G₁ c w S i ≠ 0 := left_ne_zero_of_mul_eq_one hi_prod
        have hjS' : inducedColoringWeight G₁ c w (V(G₁) \ S) j ≠ 0 :=
          right_ne_zero_of_mul_eq_one hj_prod
        let vc : V(G₁) → ℕ := fun v ↦ if v.1 ∈ S then i else j
        have hnonmono : ¬ Graph.IsMonochromaticColoring vc := fun hm ↦ by
          obtain ⟨u, huS⟩ := hSne
          obtain ⟨v, hvS'⟩ := hS'ne
          have huv := (Graph.isMonochromaticColoring_def vc).1 hm ⟨u, hSV huS⟩ ⟨v, hvS'.1⟩
          simp only [vc, huS, ↓reduceIte, hvS'.2] at huv
          exact hij huv
        have hzero : G₁.coloringWeight c w vc = 0 :=
          hG₁_ghz.nonmonochromatic_weight_eq_zero hnonmono
        have hmul : G₁.coloringWeight c w vc =
            inducedColoringWeight G₁ c w S i * inducedColoringWeight G₁ c w (V(G₁) \ S) j :=
          coloringWeight_eq_mul_of_ite G₁ c w hSV hij
        rw [hmul] at hzero
        exact mul_ne_zero hiS hjS' hzero
      omega
    · let g : Colors → G₁.edgeCut S := fun i ↦
        have hex := exists_cut_edge_of_odd_ncard hSV hSodd
          ((G₁.mem_matchingsOfColoring_iff c (fun _ ↦ i.1) i.2.some).1 i.2.some_mem).1
        ⟨(Classical.choose hex).1, (Classical.choose_spec hex).2⟩
      have hg_color : ∀ i : Colors, c (g i).1 = i.1 := fun i ↦ by
        set hex := exists_cut_edge_of_odd_ncard hSV hSodd
          ((G₁.mem_matchingsOfColoring_iff c (fun _ ↦ i.1) i.2.some).1 i.2.some_mem).1
        set e := Classical.choose hex
        have heM : e ∈ i.2.some := (Classical.choose_spec hex).1
        have hM_mem := (G₁.mem_matchingsOfColoring_iff c (fun _ ↦ i.1) i.2.some).1 i.2.some_mem
        obtain ⟨x, _, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet e.2
        obtain ⟨f, hfM, hfx, hfc⟩ := hM_mem.2 ⟨x, hxy.left_mem⟩
        have hef : e = f :=
          (Graph.isPerfectMatching_def.1 hM_mem.1).1.eq_of_inc heM hfM hxy.inc_left hfx
        exact (congrArg (fun g' : E(G₁) ↦ c g'.1) hef).trans hfc
      have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
        Subtype.ext <| by rw [← hg_color i₁, ← hg_color i₂, h]
      have hle_cut : Colors.ncard ≤ (G₁.edgeCut S).ncard := by
        have := hcut_fin.to_subtype
        have h1 : (Set.univ : Set Colors).ncard ≤ (Set.univ : Set (G₁.edgeCut S)).ncard :=
          Set.ncard_le_ncard_of_injOn g (fun _ _ ↦ trivial)
            (fun _ _ _ _ h ↦ hg_inj h)
        simpa [Set.ncard_coe] using h1
      omega
  · rw [G.matchingIndex_eq_zero_of_no_perfectMatching hpm]
    exact Nat.zero_le _

end EdgeConnectivityBound

end Papers.arxiv_2610_22190

