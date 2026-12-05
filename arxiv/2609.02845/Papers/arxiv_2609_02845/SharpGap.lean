/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxue Hu, Jiangxu Kong, Yiqiao Wang,
   "Degeneracy bounds, stability, and a sharp gap for $B$-colorings", arXiv:2609.02845,
   https://arxiv.org/abs/2609.02845. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02845.Defs
public import Papers.arxiv_2609_02845.Multigraph

import Papers.arxiv_2609_02845.CleanEndpoint
import Papers.arxiv_2609_02845.StarAndBipartite
import Papers.arxiv_2609_02845.SubcubicBipartite

/-!
# The Sharp Gap Theorem and Forbidden Interval for Loopless Multigraph $B$-Colorings

Completion of the proof of the sharp gap theorem and its dichotomy and forbidden-interval
consequences for finite simple graphs and finite loopless multigraphs of maximum degree at most
$\Delta$ ($\Delta \ge 3$), following Xiaoxue Hu, Jiangxu Kong, and Yiqiao Wang, *Degeneracy bounds,
stability, and a sharp gap for $B$-colorings* (`arXiv:2609.02845`).

## Main declarations

- **Simple-graph sharp gap**: `thm_main_simple`, `thm_sharp_gap_dichotomy_simple`,
  `no_bChromaticNumber_in_gap_simple`.
- **Loopless-multigraph sharp gap**: `thm_main`, `thm_sharp_gap_dichotomy`,
  `no_bChromaticNumber_in_gap`.

## Source correspondence

Corresponds to
`Degeneracy_bounds_stability_and_a_sharp_gap_for_B-coloring.tex`:
- `\label{sec:intro}`, `\label{thm:main}`, and `\label{sec:mainproof}`: sharp gap bound
  $q_B(G) \le \Delta(\Delta - 1)$ outside $K_{\Delta,\Delta}$ components, equality
  $q_B(G) = \Delta^2$ when a $K_{\Delta,\Delta}$ component is present, and absence of values in the
  open interval $(\Delta^2 - \Delta, \Delta^2)$.
-/

public section

open Finset SimpleGraph
open scoped Graph

namespace Papers.arxiv_2609_02845

/-! ### 1. Simple-Graph Completion of the Sharp Gap Proof -/

section SimpleGraphSharpGap

private lemma degree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  have hsub : Subtype.val '' (G.induce S).neighborSet v ⊆ G.neighborSet v.1 := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma degree_completeBipartite_eq {Δ : ℕ} (v : Fin Δ ⊕ Fin Δ)
    [Fintype ((completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborSet v)] :
    (completeBipartiteGraph (Fin Δ) (Fin Δ)).degree v = Δ := by
  rw [← ncard_neighborSet]
  rcases v with i | j
  · rw [show (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborSet (.inl i) = Set.range .inr from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  · rw [show (completeBipartiteGraph (Fin Δ) (Fin Δ)).neighborSet (.inr j) = Set.range .inl from
      by ext (a | b) <;> simp, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

private def induceUnivIso {V : Type*} (G : SimpleGraph V) {S : Set V} (hS : S = Set.univ) :
    G ≃g G.induce S where
  toFun x := ⟨x, hS ▸ trivial⟩
  invFun y := y.1
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma supp_eq_univ_of_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (D : G.ConnectedComponent) : D.supp = Set.univ := by
  ext w
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
  obtain ⟨r, hr⟩ := D.nonempty_supp
  exact (ConnectedComponent.eq.mpr (hconn r w)).symm.trans hr

private lemma no_kDeltaDelta_component_delete_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hconn : G.Connected)
    (hdeg : ∀ w, G.degree w ≤ Δ) {u v : V} (huv : G.Adj u v)
    (D : (G.deleteEdges {s(u, v)}).ConnectedComponent) :
    IsEmpty ((G.deleteEdges {s(u, v)}).induce D.supp ≃g
      completeBipartiteGraph (Fin Δ) (Fin Δ)) := by
  classical
  refine ⟨fun Φ ↦ ?_⟩
  let H := G.deleteEdges {s(u, v)}
  have : Fintype D.supp := Fintype.ofFinite _
  have hz_deg : ∀ z : D.supp, Δ ≤ H.degree z.1 := fun z ↦ by
    have heq := (Φ.degree_eq z).symm.trans (degree_completeBipartite_eq (Φ z))
    exact heq.symm.le.trans (degree_induce_le (G := H) D.supp z)
  have hdeg_lt : ∀ {a b : V}, G.Adj a b → s(a, b) = s(u, v) → H.degree a < Δ :=
    fun {a b} hab h_eq ↦ by
      have hsub : H.neighborFinset a ⊆ (G.neighborFinset a).erase b := fun w hw ↦ by
        have haw := (mem_neighborFinset H a w).mp hw
        rw [deleteEdges_adj, Set.mem_singleton_iff] at haw
        exact Finset.mem_erase.mpr ⟨fun hwb ↦ haw.2 (hwb ▸ h_eq),
          (mem_neighborFinset G a w).mpr haw.1⟩
      have hle := Finset.card_le_card hsub
      rw [card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem ((mem_neighborFinset G a b).mpr hab),
        card_neighborFinset_eq_degree] at hle
      have hpos := hab.degree_pos_left
      have hda := hdeg a
      omega
  have hu_not : u ∉ D.supp := fun hu ↦
    absurd (hz_deg ⟨u, hu⟩) (not_le_of_gt (hdeg_lt huv rfl))
  have hv_not : v ∉ D.supp := fun hv ↦
    absurd (hz_deg ⟨v, hv⟩) (not_le_of_gt (hdeg_lt huv.symm Sym2.eq_swap))
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ D.supp → y ∈ D.supp := by
    intro x y p hx
    induction p with
    | nil => exact hx
    | @cons x w y hxw _ ih =>
      refine ih ?_
      have hne_uv : s(x, w) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hu_not hx; exact hv_not hx]
      have hHxw : H.Adj x w := deleteEdges_adj.mpr ⟨hxw, Set.notMem_singleton_iff.mpr hne_uv⟩
      exact (D.mem_supp_iff w).mpr
        ((ConnectedComponent.eq.mpr hHxw.symm.reachable).trans ((D.mem_supp_iff x).mp hx))
  let z₀ := Φ.symm (.inl ⟨0, hΔ⟩)
  obtain ⟨p⟩ := hconn z₀.1 u
  exact hu_not (hwalk p z₀.2)

private lemma pos_degree_of_connected_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {a b : V} (hab : G.Adj a b) (u : V) :
    1 ≤ G.degree u := by
  by_cases hua : u = a
  · exact hua ▸ hab.degree_pos_left
  · obtain ⟨p⟩ := hconn u a
    cases p with
    | nil => exact absurd rfl hua
    | cons huw _ => exact huw.degree_pos_left

private lemma card_edgeFinset_delete_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨edgeFinset_mono (deleteEdges_le _), fun heq ↦ ?_⟩)
  have hmem : s(u, v) ∈ (G.deleteEdges {s(u, v)}).edgeFinset := heq ▸ mem_edgeFinset.mpr huv
  rw [mem_edgeFinset, edgeSet_deleteEdges] at hmem
  exact hmem.2 rfl

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  rw [← card_edgeSet, ← card_edgeSet]
  exact Fintype.card_le_of_injective (Embedding.induce S).toHom.mapEdgeSet fun e₁ e₂ h ↦
    Subtype.ext ((Sym2.map.injective Subtype.val_injective) (congrArg Subtype.val h))

private lemma isBColorable_of_edgeFinset_empty {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hemp : G.edgeFinset = ∅) (k : ℕ) : IsBColorable G k := by
  have : IsEmpty G.edgeSet := ⟨fun e ↦ by
    have hm := mem_edgeFinset.mpr e.2
    rw [hemp] at hm
    exact Finset.notMem_empty _ hm⟩
  rw [isBColorable_def]
  exact ⟨isEmptyElim, isBColoring_iff_forall_bConflictGraph.mpr fun e ↦ isEmptyElim e⟩

private lemma isBColorable_main_simple_aux {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ n → G.maxDegree ≤ Δ →
      (∀ C : G.ConnectedComponent,
        IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) →
      IsBColorable G (Δ * (Δ - 1)) := by
  intro n
  induction n with
  | zero =>
    intro V _ G _ hcard _ _
    exact isBColorable_of_edgeFinset_empty
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)) _
  | succ n ih =>
    intro V _ G _ hcard hmax hno
    classical
    refine isBColorable_iff_forall_connectedComponent.mpr fun C ↦ ?_
    let H := G.induce C.supp
    have hconnH : H.Connected := C.maximal_connected_induce_supp.prop
    have hdegH : ∀ w : C.supp, H.degree w ≤ Δ := fun w ↦
      (degree_induce_le C.supp w).trans ((G.degree_le_maxDegree w.1).trans hmax)
    have hmaxH : H.maxDegree ≤ Δ := maxDegree_le_of_forall_degree_le _ _ hdegH
    have hcardH : H.edgeFinset.card ≤ n + 1 := (card_edgeFinset_induce_le C.supp).trans hcard
    rcases H.edgeFinset.eq_empty_or_nonempty with hemp | ⟨e, he⟩
    · exact isBColorable_of_edgeFinset_empty hemp _
    · induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := mem_edgeFinset.mp he
      by_cases hlow : ∃ u : C.supp, H.degree u ≤ Δ - 1
      · obtain ⟨u, hu⟩ := hlow
        have hu_pos : 0 < (H.neighborFinset u).card := by
          rw [card_neighborFinset_eq_degree]
          exact pos_degree_of_connected_adj hconnH hab u
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hu_pos
        have huv : H.Adj u v := (mem_neighborFinset H u v).mp hv
        have hlt := card_edgeFinset_delete_lt huv
        have hmax' : (H.deleteEdges {s(u, v)}).maxDegree ≤ Δ :=
          maxDegree_le_of_forall_degree_le _ _ fun w ↦
            (degree_le_of_le (deleteEdges_le _)).trans (hdegH w)
        have hcol := ih (H.deleteEdges {s(u, v)}) (by omega) hmax'
          (no_kDeltaDelta_component_delete_edge (by omega) hconnH hdegH huv)
        exact lem_low_degree_star_isBColorable hΔ hdegH hu huv hcol
      · push Not at hlow
        have hreg : H.IsRegularOfDegree Δ := fun w ↦
          le_antisymm (hdegH w) (by have := hlow w; omega)
        by_cases hbip : H.IsBipartite
        · have hnoH : ∀ D : H.ConnectedComponent,
              IsEmpty (H.induce D.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := fun D ↦
            ⟨fun Φ ↦ (hno C).elim
              ((induceUnivIso H (supp_eq_univ_of_connected hconnH D)).trans Φ)⟩
          exact bChromaticNumber_le_iff_of_finite.mp (thm_bipartite_ge_three hΔ hbip hmaxH hnoH)
        · obtain ⟨u, v, huv, hDv, hDx⟩ := thm_clean_endpoint H hΔ hconnH hbip hreg
          have hlt := card_edgeFinset_delete_lt huv
          have hmax' : (H.deleteEdges {s(u, v)}).maxDegree ≤ Δ :=
            maxDegree_le_of_forall_degree_le _ _ fun w ↦
              (degree_le_of_le (deleteEdges_le _)).trans (hdegH w)
          have hcol := ih (H.deleteEdges {s(u, v)}) (by omega) hmax'
            (no_kDeltaDelta_component_delete_edge (by omega) hconnH hdegH huv)
          exact lem_clean_extension_isBColorable hΔ hreg huv hDv hDx hcol

/-- **Simple-graph sharp gap theorem**: for `3 ≤ Δ`, every finite simple graph `G` with
`G.maxDegree ≤ Δ` and no connected component isomorphic to `K_{Δ,Δ}` satisfies
`bChromaticNumber G ≤ Δ * (Δ - 1)`. -/
theorem thm_main_simple {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hmax : G.maxDegree ≤ Δ)
    (hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) :
    bChromaticNumber G ≤ Δ * (Δ - 1) :=
  bChromaticNumber_le_iff_of_finite.mpr
    (isBColorable_main_simple_aux hΔ G.edgeFinset.card G le_rfl hmax hno)

/-- **Simple-graph sharp gap dichotomy**: for `3 ≤ Δ`, every finite simple graph `G` with
`G.maxDegree ≤ Δ` either has no `K_{Δ,Δ}` component and satisfies
`bChromaticNumber G ≤ Δ * (Δ - 1)`, or has a `K_{Δ,Δ}` component and satisfies
`bChromaticNumber G = Δ ^ 2`. -/
theorem thm_sharp_gap_dichotomy_simple {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hmax : G.maxDegree ≤ Δ) :
    ((∀ C : G.ConnectedComponent,
        IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) ∧
      bChromaticNumber G ≤ Δ * (Δ - 1)) ∨
    ((∃ C : G.ConnectedComponent,
        Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))) ∧
      bChromaticNumber G = Δ ^ 2) := by
  classical
  by_cases hno : ∀ C : G.ConnectedComponent,
      IsEmpty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))
  · exact Or.inl ⟨hno, thm_main_simple hΔ hmax hno⟩
  · push Not at hno
    obtain ⟨C₀, ⟨Φ₀⟩⟩ := hno
    refine Or.inr ⟨⟨C₀, ⟨Φ₀⟩⟩, le_antisymm ?_ ?_⟩
    · refine bChromaticNumber_le_iff_of_finite.mpr
        (isBColorable_iff_forall_connectedComponent.mpr fun C ↦ ?_)
      by_cases hC : Nonempty (G.induce C.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ))
      · obtain ⟨Φ⟩ := hC
        have hK : IsBColorable (completeBipartiteGraph (Fin Δ) (Fin Δ)) (Δ ^ 2) := by
          rw [← bChromaticNumber_le_iff_of_finite, bChromaticNumber_completeBipartiteGraph, sq]
        exact (isBColorable_iff_of_iso Φ).mpr hK
      · rw [not_nonempty_iff] at hC
        have hconnC : (G.induce C.supp).Connected := C.maximal_connected_induce_supp.prop
        have hmaxC : (G.induce C.supp).maxDegree ≤ Δ :=
          maxDegree_le_of_forall_degree_le _ _ fun w ↦
            (degree_induce_le C.supp w).trans ((G.degree_le_maxDegree w.1).trans hmax)
        have hnoC : ∀ D : (G.induce C.supp).ConnectedComponent,
            IsEmpty ((G.induce C.supp).induce D.supp ≃g
              completeBipartiteGraph (Fin Δ) (Fin Δ)) := fun D ↦
          ⟨fun Ψ ↦ hC.elim ((induceUnivIso _ (supp_eq_univ_of_connected hconnC D)).trans Ψ)⟩
        have hcol := bChromaticNumber_le_iff_of_finite.mp (thm_main_simple hΔ hmaxC hnoC)
        exact hcol.mono (by rw [sq]; exact Nat.mul_le_mul_left Δ (Nat.sub_le Δ 1))
    · let emb := Embedding.induce (G := G) C₀.supp
      have hcont : completeBipartiteGraph (Fin Δ) (Fin Δ) ⊑ G :=
        ⟨⟨emb.toHom.comp Φ₀.symm.toHom, emb.injective.comp Φ₀.symm.injective⟩⟩
      calc Δ ^ 2 = bChromaticNumber (completeBipartiteGraph (Fin Δ) (Fin Δ)) := by
            rw [bChromaticNumber_completeBipartiteGraph, sq]
        _ ≤ bChromaticNumber G := bChromaticNumber_le_of_isContained hcont

/-- **Forbidden interval for simple graphs**: for `3 ≤ Δ`, no finite simple graph `G` with
`G.maxDegree ≤ Δ` satisfies `Δ ^ 2 - Δ < bChromaticNumber G ∧ bChromaticNumber G < Δ ^ 2`. -/
theorem no_bChromaticNumber_in_gap_simple {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hmax : G.maxDegree ≤ Δ) :
    ¬ (Δ ^ 2 - Δ < bChromaticNumber G ∧ bChromaticNumber G < Δ ^ 2) := by
  have hid : Δ * (Δ - 1) = Δ ^ 2 - Δ := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rcases thm_sharp_gap_dichotomy_simple hΔ hmax with ⟨_, hle⟩ | ⟨_, heq⟩ <;> omega

end SimpleGraphSharpGap

/-! ### 2. Loopless-Multigraph Sharp Gap Theorem and Forbidden Interval -/

section MultigraphSharpGap

private def graphIsoOfSimpleGraphIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (φ : G₁ ≃g G₂) : (Graph.ofSimpleGraph G₁).Iso (Graph.ofSimpleGraph G₂) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨φ x.1, by simp⟩
      invFun := fun y ↦ ⟨φ.symm y.1, by simp⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
  edgeEquiv :=
    (Graph.ofSimpleGraphEdgeSetEquiv G₁).trans
      (φ.mapEdgeSet.trans (Graph.ofSimpleGraphEdgeSetEquiv G₂).symm)
  map_isLink_iff e x y := by
    rw [Graph.ofSimpleGraph_isLink, Graph.ofSimpleGraph_isLink]
    have hcoe : (((Graph.ofSimpleGraphEdgeSetEquiv G₁).trans
        (φ.mapEdgeSet.trans (Graph.ofSimpleGraphEdgeSetEquiv G₂).symm)) e : Sym2 W) =
        Sym2.map φ e.1 := by
      simp [Graph.coe_ofSimpleGraphEdgeSetEquiv_symm_apply,
        Graph.coe_ofSimpleGraphEdgeSetEquiv_apply, Iso.mapEdgeSet]
    rw [hcoe]
    have he₁ : e.1 ∈ G₁.edgeSet := (Graph.edgeSet_ofSimpleGraph G₁).subset e.2
    have he₂ : Sym2.map φ e.1 ∈ G₂.edgeSet := by
      rw [← hcoe]
      exact (Graph.edgeSet_ofSimpleGraph G₂).subset
        (((Graph.ofSimpleGraphEdgeSetEquiv G₁).trans
          (φ.mapEdgeSet.trans (Graph.ofSimpleGraphEdgeSetEquiv G₂).symm)) e).2
    refine ⟨fun ⟨h, _⟩ ↦ ?_, fun ⟨h, _⟩ ↦ ?_⟩
    · have heq : e.1 = s(x.1, y.1) := (Sym2.map.injective φ.injective) (by simpa using h)
      exact ⟨heq, heq ▸ he₁⟩
    · have heq : Sym2.map φ e.1 = s(φ x.1, φ y.1) := by simp [h]
      exact ⟨heq, heq ▸ he₂⟩

private lemma first_adj_of_walk {V : Type*} {H : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (p : H.Walk x y) : ∃ z, H.Adj x z := by
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ hadj _ => exact ⟨z, hadj⟩

private lemma finite_vertexSet_of_connected_nonempty_edgeSet {α β : Type*} {K : Graph α β}
    [K.Loopless] [Finite E(K)] (hconn : K.Connected) (hne : E(K).Nonempty) : Finite V(K) := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  let linkOf (e : E(K)) := K.exists_isLink_of_mem_edgeSet e.2
  let endpt : E(K) × Bool → V(K) := fun ⟨e, b⟩ ↦
    if b then ⟨(linkOf e).choose, (linkOf e).choose_spec.choose_spec.left_mem⟩
    else ⟨(linkOf e).choose_spec.choose, (linkOf e).choose_spec.choose_spec.right_mem⟩
  refine Finite.of_surjective endpt fun ⟨w, hw⟩ ↦ ?_
  let u₀ := (linkOf ⟨e₀, he₀⟩).choose
  have hu₀ : u₀ ∈ V(K) := (linkOf ⟨e₀, he₀⟩).choose_spec.choose_spec.left_mem
  by_cases hwu : w = u₀
  · exact ⟨(⟨e₀, he₀⟩, true), Subtype.ext hwu.symm⟩
  · have hconnH : K.toSimpleGraph.Connected :=
      Graph.connected_iff_toSimpleGraph_connected.mp hconn
    obtain ⟨p⟩ := hconnH ⟨w, hw⟩ ⟨u₀, hu₀⟩
    obtain ⟨z, hadj⟩ := first_adj_of_walk (fun h ↦ hwu (congrArg Subtype.val h)) p
    obtain ⟨e, hl⟩ := (Graph.toSimpleGraph_adj_iff ⟨w, hw⟩ z).mp hadj
    let eK : E(K) := ⟨e, hl.edge_mem⟩
    have hlink : K.IsLink eK.1 (linkOf eK).choose (linkOf eK).choose_spec.choose :=
      (linkOf eK).choose_spec.choose_spec
    rcases hl.inc_left.eq_or_eq_of_isLink hlink with hw₁ | hw₂
    · exact ⟨(eK, true), Subtype.ext hw₁.symm⟩
    · exact ⟨(eK, false), Subtype.ext hw₂.symm⟩

private lemma degree_le_of_le_multigraph {α β : Type*} {G K : Graph α β} [G.Loopless]
    [Finite E(G)] (hKG : K ≤ G) (v : α) : K.degree v ≤ G.degree v := by
  have : K.Loopless := Graph.Loopless.anti hKG
  rw [Graph.degree_eq_incidenceCount, Graph.degree_eq_incidenceCount, Graph.incidenceCount_def,
    Graph.incidenceCount_def]
  exact Set.ncard_le_ncard (fun _ he ↦ he.mono hKG) (G.finite_incidenceSet v)

private lemma isBColorable_of_edgeSet_empty {α β : Type*} {K : Graph α β} (hemp : E(K) = ∅)
    (k : ℕ) : Multigraph.IsBColorable K k := by
  have : IsEmpty E(K) := ⟨fun e ↦ by rw [hemp] at e; exact e.2⟩
  rw [Multigraph.isBColorable_def]
  exact ⟨isEmptyElim, Multigraph.isBColoring_iff_forall_bConflictGraph.mpr fun e ↦ isEmptyElim e⟩

private lemma hasNoKDeltaDeltaComponent_of_connected {α β : Type*} {K : Graph α β} {Δ : ℕ}
    (hconn : K.Connected)
    (hno : IsEmpty (K.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))) :
    Multigraph.HasNoKDeltaDeltaComponent K Δ := by
  rw [Multigraph.hasNoKDeltaDeltaComponent_def]
  intro D
  have hDK : D.1 = K :=
    hconn.ext_of_isClosedSubgraph D.property.isClosedSubgraph D.property.nonempty
  rw [hDK]
  exact hno

private lemma isBColorable_of_connected_simple {α β : Type*} {K : Graph α β} [K.Simple]
    [Finite E(K)] {Δ : ℕ} (hΔ : 3 ≤ Δ) (hconn : K.Connected) (hne : E(K).Nonempty)
    (hdeg : ∀ v, K.degree v ≤ Δ)
    (hno : IsEmpty (K.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))) :
    Multigraph.IsBColorable K (Δ * (Δ - 1)) := by
  classical
  have : Finite V(K) := finite_vertexSet_of_connected_nonempty_edgeSet hconn hne
  have : Fintype V(K) := Fintype.ofFinite V(K)
  let H : SimpleGraph V(K) := K.toSimpleGraph
  let Φ : (Graph.ofSimpleGraph H).Iso K := K.ofSimpleGraphToSimpleGraphIso
  have hconnH : H.Connected := Graph.connected_iff_toSimpleGraph_connected.mp hconn
  have hmaxH : H.maxDegree ≤ Δ := by
    refine maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
    have hd1 : (Graph.ofSimpleGraph H).degree x = H.degree x := Graph.degree_ofSimpleGraph H x
    have hd2 := Φ.degree_eq ⟨x, by simp⟩
    have hv : (Φ.vertexEquiv ⟨x, by simp⟩ : α) = x.1 :=
      Graph.ofSimpleGraphToSimpleGraphIso_vertexEquiv_apply K ⟨x, by simp⟩
    rw [hv, hd1] at hd2
    exact hd2 ▸ hdeg x.1
  have hnoH : ∀ D : H.ConnectedComponent,
      IsEmpty (H.induce D.supp ≃g completeBipartiteGraph (Fin Δ) (Fin Δ)) := fun D ↦
    ⟨fun ψ ↦ by
      have hisoH : H ≃g completeBipartiteGraph (Fin Δ) (Fin Δ) :=
        (induceUnivIso H (supp_eq_univ_of_connected hconnH D)).trans ψ
      exact hno.elim (Φ.symm.trans (graphIsoOfSimpleGraphIso hisoH))⟩
  have hcolH : IsBColorable H (Δ * (Δ - 1)) :=
    bChromaticNumber_le_iff_of_finite.mp (thm_main_simple hΔ hmaxH hnoH)
  exact (Multigraph.isBColorable_iff_of_iso Φ).mp
    (Multigraph.isBColorable_ofSimpleGraph_iff.mpr hcolH)

private lemma isBColorable_main_multigraph_aux {α β : Type*} {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∀ (n : ℕ) (G : Graph α β) [G.Loopless] [Finite E(G)],
      E(G).ncard ≤ n → (∀ v, G.degree v ≤ Δ) → Multigraph.HasNoKDeltaDeltaComponent G Δ →
      Multigraph.IsBColorable G (Δ * (Δ - 1)) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ hcard _ _
    exact isBColorable_of_edgeSet_empty
      ((Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hcard)) _
  | succ n ih =>
    intro G _ _ hcard hdeg hno
    refine Multigraph.isBColorable_iff_forall_connectedComponent.mpr fun C ↦ ?_
    let K := C.1
    have hKG : K ≤ G := C.property.le
    have : K.Loopless := Graph.Loopless.anti hKG
    have : Finite E(K) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hKG.edgeSet_mono)
    have hcardK : E(K).ncard ≤ n + 1 :=
      (Set.ncard_le_ncard hKG.edgeSet_mono (Set.toFinite E(G))).trans hcard
    have hdegK : ∀ v, K.degree v ≤ Δ := fun v ↦ (degree_le_of_le_multigraph hKG v).trans (hdeg v)
    have hnoC : IsEmpty (K.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ)))) := by
      rw [Multigraph.hasNoKDeltaDeltaComponent_def] at hno
      exact hno C
    rcases E(K).eq_empty_or_nonempty with hemp | hne
    · exact isBColorable_of_edgeSet_empty hemp _
    · by_cases hpar : ∃ u v e e₀, e ≠ e₀ ∧ K.IsLink e u v ∧ K.IsLink e₀ u v
      · obtain ⟨u, v, e, e₀, hne_e, he, he₀⟩ := hpar
        have hlt : E(K.deleteEdges {e}).ncard < E(K).ncard := by
          rw [Graph.edgeSet_deleteEdges]
          exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset,
            fun h ↦ (h.ge he.edge_mem).2 rfl⟩) (Set.toFinite E(K))
        have : (K.deleteEdges {e}).Loopless := Graph.Loopless.anti Graph.deleteEdges_le
        have : Finite E(K.deleteEdges {e}) := Set.Finite.to_subtype
          ((Set.toFinite E(K)).subset Graph.deleteEdges_le.edgeSet_mono)
        have hdeg' : ∀ v, (K.deleteEdges {e}).degree v ≤ Δ := fun v ↦
          (degree_le_of_le_multigraph Graph.deleteEdges_le v).trans (hdegK v)
        have hnoK : Multigraph.HasNoKDeltaDeltaComponent K Δ :=
          hasNoKDeltaDeltaComponent_of_connected C.property.connected hnoC
        have hcol := ih (K.deleteEdges {e}) (by omega) hdeg' (hnoK.deleteEdges hdegK {e})
        exact lem_parallel_edge_isBColorable hΔ hdegK he he₀ hne_e hcol
      · have : K.Simple := ⟨fun e f x y he hf ↦ by
          by_contra hne_ef; exact hpar ⟨x, y, e, f, hne_ef, he, hf⟩⟩
        exact isBColorable_of_connected_simple hΔ C.property.connected hne hdegK hnoC

/-- **Sharp gap theorem** (`thm:main`): for `3 ≤ Δ`, every loopless finite-edge multigraph `G`
with `∀ v, G.degree v ≤ Δ` and no connected component isomorphic to the simple graph `K_{Δ,Δ}`
satisfies `Multigraph.bChromaticNumber G ≤ Δ * (Δ - 1)`. -/
theorem thm_main {α β : Type*} {G : Graph α β} [G.Loopless] [Finite E(G)]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hno : Multigraph.HasNoKDeltaDeltaComponent G Δ) :
    Multigraph.bChromaticNumber G ≤ Δ * (Δ - 1) :=
  Multigraph.bChromaticNumber_le_iff_of_finite.mpr
    (isBColorable_main_multigraph_aux hΔ E(G).ncard G le_rfl hdeg hno)

/-- **Sharp gap dichotomy for loopless multigraphs**: for `3 ≤ Δ`, every loopless finite-edge
multigraph `G` with `∀ v, G.degree v ≤ Δ` either has no `K_{Δ,Δ}` component and satisfies
`Multigraph.bChromaticNumber G ≤ Δ * (Δ - 1)`, or has a `K_{Δ,Δ}` component and satisfies
`Multigraph.bChromaticNumber G = Δ ^ 2`. -/
theorem thm_sharp_gap_dichotomy {α β : Type*} {G : Graph α β} [G.Loopless] [Finite E(G)]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) :
    (Multigraph.HasNoKDeltaDeltaComponent G Δ ∧
      Multigraph.bChromaticNumber G ≤ Δ * (Δ - 1)) ∨
    ((∃ C : G.ConnectedComponent,
        Nonempty (C.1.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))) ∧
      Multigraph.bChromaticNumber G = Δ ^ 2) := by
  classical
  by_cases hno : Multigraph.HasNoKDeltaDeltaComponent G Δ
  · exact Or.inl ⟨hno, thm_main hΔ hdeg hno⟩
  · have hno' := hno
    rw [Multigraph.hasNoKDeltaDeltaComponent_def] at hno'
    push Not at hno'
    obtain ⟨C₀, ⟨Φ₀⟩⟩ := hno'
    refine Or.inr ⟨⟨C₀, ⟨Φ₀⟩⟩, le_antisymm ?_ ?_⟩
    · refine Multigraph.bChromaticNumber_le_iff_of_finite.mpr
        (Multigraph.isBColorable_iff_forall_connectedComponent.mpr fun C ↦ ?_)
      by_cases hC :
          Nonempty (C.1.Iso (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))))
      · obtain ⟨Φ⟩ := hC
        have hK : IsBColorable (completeBipartiteGraph (Fin Δ) (Fin Δ)) (Δ ^ 2) := by
          rw [← bChromaticNumber_le_iff_of_finite, bChromaticNumber_completeBipartiteGraph, sq]
        exact (Multigraph.isBColorable_iff_of_iso Φ).mpr
          (Multigraph.isBColorable_ofSimpleGraph_iff.mpr hK)
      · rw [not_nonempty_iff] at hC
        have : C.1.Loopless := Graph.Loopless.anti C.property.le
        have : Finite E(C.1) :=
          Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
        have hdegC : ∀ v, C.1.degree v ≤ Δ :=
          fun v ↦ (degree_le_of_le_multigraph C.property.le v).trans (hdeg v)
        have hnoC : Multigraph.HasNoKDeltaDeltaComponent C.1 Δ :=
          hasNoKDeltaDeltaComponent_of_connected C.property.connected hC
        have hcol := Multigraph.bChromaticNumber_le_iff_of_finite.mp (thm_main hΔ hdegC hnoC)
        exact hcol.mono (by rw [sq]; exact Nat.mul_le_mul_left Δ (Nat.sub_le Δ 1))
    · calc Δ ^ 2 = bChromaticNumber (completeBipartiteGraph (Fin Δ) (Fin Δ)) := by
            rw [bChromaticNumber_completeBipartiteGraph, sq]
        _ = Multigraph.bChromaticNumber
              (Graph.ofSimpleGraph (completeBipartiteGraph (Fin Δ) (Fin Δ))) :=
            (Multigraph.bChromaticNumber_ofSimpleGraph _).symm
        _ = Multigraph.bChromaticNumber C₀.1 := (Multigraph.bChromaticNumber_eq_of_iso Φ₀).symm
        _ ≤ Multigraph.bChromaticNumber G := Multigraph.bChromaticNumber_le_of_le C₀.property.le

/-- **Forbidden interval for loopless multigraphs**: for `3 ≤ Δ`, no loopless finite-edge
multigraph `G` with `∀ v, G.degree v ≤ Δ` satisfies
`Δ ^ 2 - Δ < Multigraph.bChromaticNumber G ∧ Multigraph.bChromaticNumber G < Δ ^ 2`. -/
theorem no_bChromaticNumber_in_gap {α β : Type*} {G : Graph α β} [G.Loopless] [Finite E(G)]
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) :
    ¬ (Δ ^ 2 - Δ < Multigraph.bChromaticNumber G ∧ Multigraph.bChromaticNumber G < Δ ^ 2) := by
  have hid : Δ * (Δ - 1) = Δ ^ 2 - Δ := by rw [sq, Nat.mul_sub_left_distrib, mul_one]
  rcases thm_sharp_gap_dichotomy hΔ hdeg with ⟨_, hle⟩ | ⟨_, heq⟩ <;> omega

end MultigraphSharpGap

end Papers.arxiv_2609_02845
