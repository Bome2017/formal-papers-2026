module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Lanyanni Zhang, Meiqin Wei, Mark
   Budden, "Gallai-Ramsey Numbers for $\ell$-Connected Graphs", arXiv:2601.13944,
   https://arxiv.org/abs/2601.13944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith

/-!
# Matula's Ramsey Numbers for $\ell$-Connected Graphs

This module formalizes Matula's theorem on the multicolor and 2-color Ramsey numbers for the
family $\mathcal{F}^\ell$ of $\ell$-vertex-connected simple graphs, proving all bounds in Lean
with standard axioms.

## Main declarations

* `matula_exists_subgraph_isVertexConnected_iff_isContained`,
  `matula_completeBipartiteGraph_isVertexConnected`: equivalence between subgraph connectivity
  and graph containment, and vertex connectivity of $K_{\ell, \ell}$.
* `matula_card_edgeFinset_lt`: Mader/Matula extremal edge-density bound for finite graphs without
  an $\ell$-vertex-connected subgraph.
* `matula_two_color_card_edgeFinset_le`: refined 2-color extremal edge bound excluding large
  monochromatic bipartite structures.
* `matula_exists_topEdgeLabeling_not_isVertexConnected_of_le`: Walecki zig-zag path coloring
  establishing the general lower bound $2k(\ell - 1) + 1 \le \mathrm{R}_k(\mathcal{F}^\ell)$.
* `matula_ramsey_upper_of_le`, `matula_two_color_ramsey_upper_of_le`,
  `matula_two_color_ramsey_upper_of_lt`: coloring-form Ramsey upper bounds for $k \ge 1$ and
  $k = 2$ (including the sharper bound $\le (3 + \sqrt{11/3})(\ell - 1)$ for $\ell \ge 3$).
* `matula_connectivity_ramsey_bounds`, `matula_two_color_connectivity_ramsey_bounds`,
  `matula_two_color_connectivity_ramsey_le`: `sInf` Ramsey-number bounds matching Matula's
  theorem for all $k, \ell \ge 2$.

## Source correspondence

Corresponds to `Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`:
* `\label{Thm:Connectivity}`: `matula_connectivity_ramsey_bounds`,
  `matula_two_color_connectivity_ramsey_bounds`, `matula_two_color_connectivity_ramsey_le`,
  and the underlying coloring theorems `matula_exists_topEdgeLabeling_not_isVertexConnected_of_le`,
  `matula_ramsey_upper_of_le`, `matula_two_color_ramsey_upper_of_le`,
  `matula_two_color_ramsey_upper_of_lt`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped SimpleGraph

namespace Papers.arxiv_2601_13944

/-! ### 1. Subgraph Containment, Pullbacks, and Complete Bipartite Connectivity -/

private lemma subgraph_isVertexConnected_of_embedding {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph W} (f : G ↪g G') {ℓ : ℕ} (H : G.Subgraph)
    (hH : H.coe.IsVertexConnected ℓ) :
    ∃ K : G'.Subgraph, K.coe.IsVertexConnected ℓ := by
  have hsub : H.coe ⊑ G' := H.coe_isContained.trans f.isContained
  obtain ⟨K, ⟨e⟩⟩ := SimpleGraph.isContained_iff_exists_iso_subgraph.mp hsub
  exact ⟨K, (e.isVertexConnected_iff).mpr hH⟩

private lemma labelGraph_pullback_eq_induce {V K : Type*} (C : SimpleGraph.TopEdgeLabeling V K)
    (U : Set V) (c : K) :
    (C.pullback (Function.Embedding.subtype (· ∈ U))).labelGraph c =
      (C.labelGraph c).induce U := by
  ext x y
  simp only [SimpleGraph.TopEdgeLabeling.labelGraph_adj, SimpleGraph.induce_adj]
  exact ⟨fun ⟨h, hc⟩ ↦ ⟨Subtype.coe_ne_coe.mpr h, hc⟩,
    fun ⟨h, hc⟩ ↦ ⟨Subtype.coe_ne_coe.mp h, hc⟩⟩

/-- On a finite vertex type, possessing an `ℓ`-vertex-connected subgraph is equivalent to
containing an isomorphic copy of an `ℓ`-vertex-connected simple graph on `Fin m` for some `m`. -/
theorem matula_exists_subgraph_isVertexConnected_iff_isContained {V : Type*} [Finite V]
    (G : SimpleGraph V) (ℓ : ℕ) :
    (∃ H : G.Subgraph, H.coe.IsVertexConnected ℓ) ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)), H.IsVertexConnected ℓ ∧ H ⊑ G := by
  classical
  constructor
  · rintro ⟨H, hH⟩
    let _ : Fintype H.verts := Fintype.ofFinite H.verts
    let m := Fintype.card H.verts
    let e : Fin m ≃ H.verts := (Fintype.equivFin H.verts).symm
    let H' : SimpleGraph (Fin m) := H.coe.comap e
    let iso : H' ≃g H.coe :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    refine ⟨m, H', (iso.isVertexConnected_iff).mp hH, ?_⟩
    exact iso.isContained.trans H.coe_isContained
  · rintro ⟨m, H, hH, hsub⟩
    obtain ⟨K, ⟨e⟩⟩ := SimpleGraph.isContained_iff_exists_iso_subgraph.mp hsub
    exact ⟨K, (e.isVertexConnected_iff).mpr hH⟩

/-- The balanced complete bipartite graph `K_{m+1, m+1}` is `(m + 1)`-vertex-connected. -/
theorem matula_completeBipartiteGraph_isVertexConnected (m : ℕ) :
    (_root_.completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))).IsVertexConnected
      (m + 1 : ℕ) := by
  classical
  let K := _root_.completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin]
    exact_mod_cast (by omega : m + 1 + 1 ≤ m + 1 + (m + 1))
  · have hSfin : S.Finite := Set.toFinite S
    have hScard : hSfin.toFinset.card < m + 1 := by
      have h1 : (hSfin.toFinset.card : ℕ∞) = S.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hSfin.coe_toFinset]
      exact Nat.cast_lt.mp (h1.symm ▸ hS)
    have hside : ∀ (f : Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1)),
        Function.Injective f → ∃ a₀ : Fin (m + 1), f a₀ ∉ S := by
      intro f hinj
      by_contra! hsub
      have hle : m + 1 ≤ hSfin.toFinset.card := by
        calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Fintype.card_fin _).symm
          _ = ((Finset.univ : Finset (Fin (m + 1))).image f).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ hSfin.toFinset.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
              exact hSfin.mem_toFinset.mpr (hsub a)
      omega
    obtain ⟨a₀, ha₀⟩ := hside Sum.inl Sum.inl_injective
    obtain ⟨b₀, hb₀⟩ := hside Sum.inr Sum.inr_injective
    have hreach : ∀ x : ↥Sᶜ, (K.induce Sᶜ).Reachable ⟨Sum.inl a₀, ha₀⟩ x := by
      rintro ⟨x, hx⟩
      cases x with
      | inl a =>
        have h1 : (K.induce Sᶜ).Adj ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b₀, hb₀⟩ := by simp [K]
        have h2 : (K.induce Sᶜ).Adj ⟨Sum.inr b₀, hb₀⟩ ⟨Sum.inl a, hx⟩ := by simp [K]
        exact h1.reachable.trans h2.reachable
      | inr b =>
        have h1 : (K.induce Sᶜ).Adj ⟨Sum.inl a₀, ha₀⟩ ⟨Sum.inr b, hx⟩ := by simp [K]
        exact h1.reachable
    intro x y
    exact (hreach x).symm.trans (hreach y)

/-! ### 2. Cut Decomposition and Edge Counting for Graphs Without $\ell$-Connected Subgraphs -/

private lemma exists_cut_partition_of_no_vertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (m : ℕ) (hcard : m + 2 ≤ Fintype.card V)
    (hno : ∀ H : G.Subgraph, ¬ H.coe.IsVertexConnected (m + 1)) :
    ∃ (S A B : Finset V),
      Disjoint S A ∧ Disjoint S B ∧ Disjoint A B ∧
      S ∪ A ∪ B = Finset.univ ∧
      S.card ≤ m ∧ 1 ≤ A.card ∧ 1 ≤ B.card ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  have hnot : ¬ G.IsVertexConnected (m + 1 : ℕ) := by
    intro hG
    exact hno ⊤ (by simpa using (SimpleGraph.Subgraph.topIso.isVertexConnected_iff).mp hG)
  rw [SimpleGraph.isVertexConnected_iff] at hnot
  have hVcard : ((m + 1 : ℕ) : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  push Not at hnot
  obtain ⟨Sset, hSlt, hnp⟩ := hnot hVcard
  let S : Finset V := Sset.toFinset
  have hScard : S.card ≤ m := by
    have h1 : (S.card : ℕ∞) = Sset.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    have h2 : (S.card : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := h1.symm ▸ hSlt
    have h3 : S.card < m + 1 := Nat.cast_lt.mp h2
    omega
  have hScompl : (S : Set V)ᶜ = Ssetᶜ := by simp [S]
  have hnp' : ¬ (G.induce (S : Set V)ᶜ).Preconnected := by rwa [hScompl]
  unfold SimpleGraph.Preconnected at hnp'
  push Not at hnp'
  obtain ⟨u, v, huv⟩ := hnp'
  let A : Finset V := Finset.univ.filter fun w ↦
    ∃ hw : w ∈ (S : Set V)ᶜ, (G.induce (S : Set V)ᶜ).Reachable u ⟨w, hw⟩
  let B : Finset V := (Finset.univ \ S) \ A
  have hSA : Disjoint S A := Finset.disjoint_left.mpr fun x hxS hxA ↦
    (Finset.mem_filter.mp hxA).2.1 hxS
  have hSB : Disjoint S B := Finset.disjoint_left.mpr fun x hxS hxB ↦
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxB).1).2 hxS
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
    (Finset.mem_sdiff.mp hxB).2 hxA
  have huniv : S ∪ A ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, B, Finset.mem_sdiff, true_and]
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inl hxS)
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inr hxA)
      · exact Or.inr ⟨hxS, hxA⟩
  have huA : u.1 ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, SimpleGraph.Reachable.refl _⟩
  have hvB : v.1 ∈ B := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩, fun hvA ↦ ?_⟩
    obtain ⟨hw, hr⟩ := (Finset.mem_filter.mp hvA).2
    exact huv (by convert hr)
  have hno_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨haS, hra⟩ := (Finset.mem_filter.mp ha).2
    have hbS : b ∈ (S : Set V)ᶜ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    have hadj' : (G.induce (S : Set V)ᶜ).Adj ⟨a, haS⟩ ⟨b, hbS⟩ := hadj
    have hbA : b ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbS, hra.trans hadj'.reachable⟩
    exact (Finset.mem_sdiff.mp hb).2 hbA
  exact ⟨S, A, B, hSA, hSB, hAB, huniv, hScard,
    Finset.card_pos.mpr ⟨u.1, huA⟩, Finset.card_pos.mpr ⟨v.1, hvB⟩, hno_adj⟩

private lemma card_edgeFinset_le_cut_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S A B : Finset V} (huniv : S ∪ A ∪ B = Finset.univ)
    (hno_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    let US : Set V := (A ∪ S : Finset V)
    let VS : Set V := (B ∪ S : Finset V)
    G.edgeFinset.card ≤ (G.induce US).edgeFinset.card + (G.induce VS).edgeFinset.card := by
  classical
  intro US VS
  let fU : Sym2 US → Sym2 V := Sym2.map Subtype.val
  let fV : Sym2 VS → Sym2 V := Sym2.map Subtype.val
  have hsub : G.edgeFinset ⊆
      (G.induce US).edgeFinset.image fU ∪ (G.induce VS).edgeFinset.image fV := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hx : x ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ x
      have hy : y ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ y
      have hor : (x ∈ US ∧ y ∈ US) ∨ (x ∈ VS ∧ y ∈ VS) := by
        simp only [US, VS, Finset.mem_coe, Finset.mem_union] at hx hy ⊢
        rcases hx with (hxS | hxA) | hxB <;> rcases hy with (hyS | hyA) | hyB
        · exact Or.inl ⟨Or.inr hxS, Or.inr hyS⟩
        · exact Or.inl ⟨Or.inr hxS, Or.inl hyA⟩
        · exact Or.inr ⟨Or.inr hxS, Or.inl hyB⟩
        · exact Or.inl ⟨Or.inl hxA, Or.inr hyS⟩
        · exact Or.inl ⟨Or.inl hxA, Or.inl hyA⟩
        · exact False.elim (hno_adj x hxA y hyB hadj)
        · exact Or.inr ⟨Or.inl hxB, Or.inr hyS⟩
        · exact False.elim (hno_adj y hyA x hxB hadj.symm)
        · exact Or.inr ⟨Or.inl hxB, Or.inl hyB⟩
      rcases hor with ⟨hxU, hyU⟩ | ⟨hxV, hyV⟩
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s(⟨x, hxU⟩, ⟨y, hyU⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨s(⟨x, hxV⟩, ⟨y, hyV⟩), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
  calc G.edgeFinset.card
      ≤ ((G.induce US).edgeFinset.image fU ∪ (G.induce VS).edgeFinset.image fV).card :=
          Finset.card_le_card hsub
    _ ≤ ((G.induce US).edgeFinset.image fU).card + ((G.induce VS).edgeFinset.image fV).card :=
          Finset.card_union_le _ _
    _ ≤ (G.induce US).edgeFinset.card + (G.induce VS).edgeFinset.card :=
          add_le_add Finset.card_image_le Finset.card_image_le

private lemma card_edgeFinset_le_cut_side {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S A B : Finset V} (huniv : S ∪ A ∪ B = Finset.univ)
    (hno_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    let VS : Set V := (B ∪ S : Finset V)
    G.edgeFinset.card ≤ A.card.choose 2 + A.card * S.card + (G.induce VS).edgeFinset.card := by
  classical
  intro VS
  let EA := (⊤ : SimpleGraph A).edgeFinset.image (Sym2.map Subtype.val)
  let EAS := (A ×ˢ S).image fun p : V × V ↦ s(p.1, p.2)
  let EV := (G.induce VS).edgeFinset.image (Sym2.map Subtype.val)
  have hsub : G.edgeFinset ⊆ EA ∪ EAS ∪ EV := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      have hne : x ≠ y := hadj.ne
      have hx : x ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ x
      have hy : y ∈ S ∪ A ∪ B := by rw [huniv]; exact Finset.mem_univ y
      simp only [Finset.mem_union] at hx hy
      rcases hx with (hxS | hxA) | hxB <;> rcases hy with (hyS | hyA) | hyB
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨x, Finset.mem_coe.mpr (Finset.mem_union_right _ hxS)⟩,
            ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right _ hyS)⟩),
            SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(y, x), Finset.mem_product.mpr ⟨hyA, hxS⟩, Sym2.eq_swap⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨x, Finset.mem_coe.mpr (Finset.mem_union_right _ hxS)⟩,
            ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ hyB)⟩),
            SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxA, hyS⟩, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨s(⟨x, hxA⟩, ⟨y, hyA⟩),
            SimpleGraph.mem_edgeFinset.mpr (by simp [hne]), rfl⟩))
      · exact False.elim (hno_adj x hxA y hyB hadj)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨x, Finset.mem_coe.mpr (Finset.mem_union_left _ hxB)⟩,
            ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right _ hyS)⟩),
            SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
      · exact False.elim (hno_adj y hyA x hxB hadj.symm)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨s(⟨x, Finset.mem_coe.mpr (Finset.mem_union_left _ hxB)⟩,
            ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ hyB)⟩),
            SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)
  have hEA : EA.card ≤ A.card.choose 2 := by
    calc EA.card ≤ (⊤ : SimpleGraph A).edgeFinset.card := Finset.card_image_le
      _ = (Fintype.card A).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      _ = A.card.choose 2 := by rw [Fintype.card_coe]
  have hEAS : EAS.card ≤ A.card * S.card :=
    Finset.card_image_le.trans_eq (Finset.card_product A S)
  calc G.edgeFinset.card
      ≤ (EA ∪ EAS ∪ EV).card := Finset.card_le_card hsub
    _ ≤ (EA ∪ EAS).card + EV.card := Finset.card_union_le _ _
    _ ≤ EA.card + EAS.card + EV.card := add_le_add (Finset.card_union_le EA EAS) le_rfl
    _ ≤ A.card.choose 2 + A.card * S.card + (G.induce VS).edgeFinset.card :=
          add_le_add (add_le_add hEA hEAS) Finset.card_image_le

private lemma intCast_card_edgeFinset_top {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (6 : ℤ) * (G.edgeFinset.card : ℤ) ≤
      3 * (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) := by
  classical
  have hle : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
    rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)]
    refine Finset.card_le_card fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y => exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp he).ne
  have h2 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hle' : 2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  cases hV : Fintype.card V with
  | zero =>
    have h0 : G.edgeFinset.card = 0 := by
      have : G.edgeFinset.card ≤ 0 := by simpa [hV] using hle
      omega
    simp [h0]
  | succ k =>
    have hk : ((k + 1 - 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
    have hle'' : 2 * G.edgeFinset.card ≤ (k + 1) * (k + 1 - 1) := by simpa [hV] using hle'
    have hleZ : (2 : ℤ) * (G.edgeFinset.card : ℤ) ≤
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) := by
      rw [← hk]
      exact_mod_cast hle''
    linarith

private lemma intCast_choose_two_eq (a : ℕ) :
    (6 : ℤ) * ((a.choose 2 : ℕ) : ℤ) = 3 * (a : ℤ) * ((a : ℤ) - 1) := by
  have h2 : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  cases a with
  | zero => simp
  | succ k =>
    have hk : ((k + 1 - 1 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by omega
    have hz : (2 : ℤ) * ((Nat.choose (k + 1) 2 : ℕ) : ℤ) =
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) := by
      rw [← hk]
      exact_mod_cast h2
    linarith

/-! ### 3. Two-Color (`g6`) and One-Color (`f6`) Extremal Edge Bounds -/

private def g6 (m x : ℕ) : ℤ :=
  if x ≤ m then 3 * (x : ℤ) * ((x : ℤ) - 1)
  else if x ≤ 2 * m then 3 * (x : ℤ) * ((x : ℤ) - 1) - 2 * (((x : ℤ) - m) ^ 2 - 1)
  else (9 * (m : ℤ) - 3) * (x : ℤ) - 8 * (m : ℤ) ^ 2 + 2

private lemma g6_step (m x s a b : ℕ) (hx : m + 2 ≤ x)
    (hs : s ≤ m) (ha : 1 ≤ a) (hab : a ≤ b) (hsum : a + b + s = x) (ham : a ≤ m) :
    3 * (a : ℤ) * ((a : ℤ) - 1) + 6 * (a : ℤ) * (s : ℤ) + g6 m (b + s) ≤ g6 m x := by
  have hxm : (x : ℤ) = a + b + s := by exact_mod_cast hsum.symm
  by_cases hx2 : x ≤ 2 * m
  · have hbs2 : b + s ≤ 2 * m := by omega
    by_cases hbsm : b + s ≤ m
    · simp only [g6, show ¬ x ≤ m by omega, hx2, hbsm, ↓reduceIte]
      have h1 : (x : ℤ) - m ≤ a := by omega
      have h2 : ((x : ℤ) - m) ^ 2 ≤ (a : ℤ) ^ 2 := by nlinarith
      have h3 : (a : ℤ) ^ 2 ≤ (a : ℤ) * b := by nlinarith
      rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
      nlinarith
    · simp only [g6, show ¬ x ≤ m by omega, hx2, hbsm, hbs2, ↓reduceIte]
      rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
      nlinarith
  · have hbsm : ¬ b + s ≤ m := by omega
    by_cases hbs2 : b + s ≤ 2 * m
    · simp only [g6, show ¬ x ≤ m by omega, hx2, hbsm, hbs2, ↓reduceIte]
      rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
      set u : ℤ := 2 * (m : ℤ) - ((b : ℤ) + s)
      set v : ℤ := (m : ℤ) - a
      have hu0 : 0 ≤ u := by omega
      have hv0 : 0 ≤ v := by omega
      have huv : u + v ≤ (m : ℤ) - 1 := by omega
      by_cases hle : u ≤ v
      · have hs1 : (s : ℤ) ≤ m := by exact_mod_cast hs
        have id1 : (9 * (m : ℤ) - 3) * x - 8 * (m : ℤ) ^ 2 + 2 -
            (3 * (a : ℤ) * (a - 1) + 6 * a * s +
              (3 * ((b : ℤ) + s) * ((b : ℤ) + s - 1) - 2 * (((b : ℤ) + s - m) ^ 2 - 1))) =
            (3 * v - u) * (m - u - v) + 2 * u * (v - u) + 6 * a * ((m : ℤ) - s) := by
          dsimp only [u, v]
          rw [hxm]
          ring
        have t1 : 0 ≤ (3 * v - u) * ((m : ℤ) - u - v) := mul_nonneg (by omega) (by omega)
        have t2 : 0 ≤ 2 * u * (v - u) := mul_nonneg (mul_nonneg (by norm_num) hu0) (by omega)
        have t3 : 0 ≤ 6 * (a : ℤ) * ((m : ℤ) - s) :=
          mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)
        linarith
      · have hvu : v ≤ u := by omega
        have id2 : (9 * (m : ℤ) - 3) * x - 8 * (m : ℤ) ^ 2 + 2 -
            (3 * (a : ℤ) * (a - 1) + 6 * a * s +
              (3 * ((b : ℤ) + s) * ((b : ℤ) + s - 1) - 2 * (((b : ℤ) + s - m) ^ 2 - 1))) =
            2 * ((m : ℤ) - u - v) * u + 3 * (m - u - v) * (u - v) + 4 * u * (u - v) +
              6 * a * ((b : ℤ) + s - a - s) := by
          dsimp only [u, v]
          rw [hxm]
          ring
        have t1 : 0 ≤ 2 * ((m : ℤ) - u - v) * u :=
          mul_nonneg (mul_nonneg (by norm_num) (by omega)) hu0
        have t2 : 0 ≤ 3 * ((m : ℤ) - u - v) * (u - v) :=
          mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)
        have t3 : 0 ≤ 4 * u * (u - v) := mul_nonneg (mul_nonneg (by norm_num) hu0) (by omega)
        have t4 : 0 ≤ 6 * (a : ℤ) * ((b : ℤ) + s - a - s) :=
          mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)
        linarith
    · simp only [g6, show ¬ x ≤ m by omega, hx2, hbsm, hbs2, ↓reduceIte]
      rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
      nlinarith

private def f6 (m x : ℕ) : ℤ :=
  if x ≤ m then 3 * (x : ℤ) * ((x : ℤ) - 1)
  else if x ≤ 2 * m then 3 * (x : ℤ) * ((x : ℤ) - 1) - 2 * (((x : ℤ) - m) ^ 2 - 1)
  else 10 * (m : ℤ) * ((x : ℤ) - m) - 4 * (m : ℤ) + 2

private lemma g6_le_f6 (m x : ℕ) : g6 m x ≤ f6 m x := by
  dsimp only [g6, f6]
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · have hxge : 2 * (m : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : 2 * m + 1 ≤ x)
    nlinarith

private lemma f6_step_small (m x s a b : ℕ) (hx : m + 2 ≤ x)
    (hs : s ≤ m) (ha : 1 ≤ a) (hab : a ≤ b) (hsum : a + b + s = x) (ham : a ≤ m) :
    3 * (a : ℤ) * ((a : ℤ) - 1) + 6 * (a : ℤ) * (s : ℤ) + f6 m (b + s) ≤ f6 m x := by
  have hgs := g6_step m x s a b hx hs ha hab hsum ham
  have hgf := g6_le_f6 m x
  by_cases hbs2 : b + s ≤ 2 * m
  · have heq : f6 m (b + s) = g6 m (b + s) := by
      dsimp only [f6, g6]
      split_ifs <;> rfl
    linarith
  · have hx2 : ¬ x ≤ 2 * m := by omega
    simp only [f6, show ¬ x ≤ m by omega, hx2, show ¬ b + s ≤ m by omega, hbs2, ↓reduceIte]
    rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
    have hxm : (x : ℤ) = a + b + s := by exact_mod_cast hsum.symm
    nlinarith

private lemma f6_step_large (m x s a b : ℕ) (hm : 1 ≤ m)
    (hs : s ≤ m) (hab : a ≤ b) (hsum : a + b + s = x) (ham : ¬ a ≤ m) :
    f6 m (a + s) + f6 m (b + s) ≤ f6 m x := by
  have hxm : (x : ℤ) = a + b + s := by exact_mod_cast hsum.symm
  have hx2 : ¬ x ≤ 2 * m := by omega
  have hasm : ¬ a + s ≤ m := by omega
  have hbsm : ¬ b + s ≤ m := by omega
  by_cases has2 : a + s ≤ 2 * m <;> by_cases hbs2 : b + s ≤ 2 * m
  · simp only [f6, show ¬ x ≤ m by omega, hx2, hasm, has2, hbsm, hbs2, ↓reduceIte]
    rw [show ((a + s : ℕ) : ℤ) = (a : ℤ) + (s : ℤ) by push_cast; rfl]
    rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
    set u : ℤ := (a : ℤ) + s - m
    set v : ℤ := (b : ℤ) + s - m
    have h1 : 0 ≤ ((m : ℤ) - u) * u := by
      have : u ≤ m := by omega
      have : (s : ℤ) + 1 ≤ u := by omega
      nlinarith
    have h2 : 0 ≤ ((m : ℤ) - v) * v := by
      have : v ≤ m := by omega
      have : (s : ℤ) + 1 ≤ v := by omega
      nlinarith
    have h3 : 0 ≤ (m : ℤ) * ((m : ℤ) - 1 - s) := by
      have : 0 ≤ (m : ℤ) := by positivity
      have : 0 ≤ (m : ℤ) - 1 - s := by omega
      nlinarith
    nlinarith
  · simp only [f6, show ¬ x ≤ m by omega, hx2, hasm, has2, hbsm, hbs2, ↓reduceIte]
    rw [show ((a + s : ℕ) : ℤ) = (a : ℤ) + (s : ℤ) by push_cast; rfl]
    rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
    have h1 : ((a : ℤ) + s - m) ^ 2 ≤ (m : ℤ) * ((a : ℤ) + s - m) := by nlinarith
    nlinarith
  · exfalso; omega
  · simp only [f6, show ¬ x ≤ m by omega, hx2, hasm, has2, hbsm, hbs2, ↓reduceIte]
    rw [show ((a + s : ℕ) : ℤ) = (a : ℤ) + (s : ℤ) by push_cast; rfl]
    rw [show ((b + s : ℕ) : ℤ) = (b : ℤ) + (s : ℤ) by push_cast; rfl]
    nlinarith

private lemma f6_lt_ten_mul (m x : ℕ) (hm : 1 ≤ m) (hx : 2 ≤ x) :
    f6 m x < 10 * (m : ℤ) * ((x : ℤ) - 1) := by
  dsimp only [f6]
  split_ifs with h1 h2
  · have h3 : (x : ℤ) - 1 > 0 := by omega
    have h4 : (3 : ℤ) * x ≤ 3 * m := by exact_mod_cast Nat.mul_le_mul_left 3 h1
    nlinarith
  · have h3 : (x : ℤ) ≤ 2 * m := by exact_mod_cast h2
    have h4 : (m : ℤ) + 1 ≤ x := by exact_mod_cast (by omega : m + 1 ≤ x)
    nlinarith
  · nlinarith

private lemma six_cut_side_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S A B : Finset V} (huniv : S ∪ A ∪ B = Finset.univ)
    (hno_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    6 * (G.edgeFinset.card : ℤ) ≤
      3 * (A.card : ℤ) * ((A.card : ℤ) - 1) + 6 * (A.card : ℤ) * (S.card : ℤ) +
        6 * ((G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.card : ℤ) := by
  have hcut := card_edgeFinset_le_cut_side G huniv hno_adj
  have hc : (G.edgeFinset.card : ℤ) ≤ (A.card.choose 2 : ℤ) +
      (A.card : ℤ) * (S.card : ℤ) +
      ((G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.card : ℤ) := by
    exact_mod_cast hcut
  have h6 : 6 * (G.edgeFinset.card : ℤ) ≤
      6 * ((A.card.choose 2 : ℕ) : ℤ) + 6 * (A.card : ℤ) * (S.card : ℤ) +
        6 * ((G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.card : ℤ) := by
    linarith
  rwa [intCast_choose_two_eq] at h6

private lemma card_edgeFinset_six_le_f6 :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ),
      1 ≤ m → Fintype.card V = n →
      (∀ H : G.Subgraph, ¬ H.coe.IsVertexConnected (m + 1)) →
      6 * (G.edgeFinset.card : ℤ) ≤ f6 m n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ m hm hn hno
    classical
    by_cases hsmall : n ≤ m + 1
    · have htop := intCast_card_edgeFinset_top G
      rw [hn] at htop
      have hf6 : f6 m n = 3 * (n : ℤ) * ((n : ℤ) - 1) := by
        dsimp only [f6]
        split_ifs with h1 h2
        · rfl
        · have heq : n = m + 1 := by omega
          subst heq
          push_cast
          ring
        · exfalso; omega
      linarith
    · have hcard : m + 2 ≤ Fintype.card V := by omega
      obtain ⟨S, A, B, hSA, hSB, hAB, huniv, hScard, hApos, hBpos, hno_adj⟩ :=
        exists_cut_partition_of_no_vertexConnected G m hcard hno
      have hVsum : S.card + A.card + B.card = n := by
        rw [← Finset.card_union_of_disjoint hSA,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          huniv, Finset.card_univ, hn]
      wlog hab : A.card ≤ B.card generalizing A B
      · have hba : B.card ≤ A.card := by omega
        have huniv' : S ∪ B ∪ A = Finset.univ := by
          rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
        have hno_adj' : ∀ b ∈ B, ∀ a ∈ A, ¬ G.Adj b a := fun b hb a ha hadj ↦
          hno_adj a ha b hb hadj.symm
        exact this B A hSB hSA hAB.symm huniv' hBpos hApos hno_adj' (by omega) hba
      let US : Finset V := A ∪ S
      let VS : Finset V := B ∪ S
      have hUS_card : Fintype.card (US : Set V) = A.card + S.card :=
        (Fintype.card_coe US).trans (Finset.card_union_of_disjoint hSA.symm)
      have hVS_card : Fintype.card (VS : Set V) = B.card + S.card :=
        (Fintype.card_coe VS).trans (Finset.card_union_of_disjoint hSB.symm)
      have hnoU : ∀ H : (G.induce (US : Set V)).Subgraph, ¬ H.coe.IsVertexConnected (m + 1) := by
        intro H hH
        obtain ⟨K, hK⟩ := subgraph_isVertexConnected_of_embedding
          (SimpleGraph.Embedding.induce (US : Set V)) H hH
        exact hno K hK
      have hnoV : ∀ H : (G.induce (VS : Set V)).Subgraph, ¬ H.coe.IsVertexConnected (m + 1) := by
        intro H hH
        obtain ⟨K, hK⟩ := subgraph_isVertexConnected_of_embedding
          (SimpleGraph.Embedding.induce (VS : Set V)) H hH
        exact hno K hK
      have hIH_U := ih (A.card + S.card) (by omega) (G.induce (US : Set V)) m hm hUS_card hnoU
      have hIH_V := ih (B.card + S.card) (by omega) (G.induce (VS : Set V)) m hm hVS_card hnoV
      by_cases ham : A.card ≤ m
      · have h6cut := six_cut_side_bound G huniv hno_adj
        have hstep := f6_step_small m n S.card A.card B.card (by omega)
          hScard hApos hab (by omega : A.card + B.card + S.card = n) ham
        linarith
      · have hcut := card_edgeFinset_le_cut_induce G huniv hno_adj
        have h6cut : 6 * (G.edgeFinset.card : ℤ) ≤
            6 * ((G.induce (US : Set V)).edgeFinset.card : ℤ) +
              6 * ((G.induce (VS : Set V)).edgeFinset.card : ℤ) := by
          have hc : (G.edgeFinset.card : ℤ) ≤
              ((G.induce (US : Set V)).edgeFinset.card : ℤ) +
                ((G.induce (VS : Set V)).edgeFinset.card : ℤ) := by
            exact_mod_cast hcut
          linarith
        have hstep := f6_step_large m n S.card A.card B.card hm hScard hab
          (by omega : A.card + B.card + S.card = n) ham
        linarith

/-- Mader–Matula extremal edge bound: a finite graph `G` on `n ≥ 2` vertices containing no
`(m + 1)`-vertex-connected subgraph (`m ≥ 1`) has strictly fewer than `(5/3) * m * (n - 1)` edges,
equivalently `3 * #G.edgeFinset < 5 * m * (Fintype.card V - 1)`. -/
theorem matula_card_edgeFinset_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hV : 2 ≤ Fintype.card V) (hno : ∀ H : G.Subgraph, ¬ H.coe.IsVertexConnected (m + 1)) :
    3 * G.edgeFinset.card < 5 * m * (Fintype.card V - 1) := by
  have hle := card_edgeFinset_six_le_f6 (Fintype.card V) G m hm rfl hno
  have hlt := f6_lt_ten_mul m (Fintype.card V) hm hV
  have hZ : (3 : ℤ) * (G.edgeFinset.card : ℤ) < 5 * (m : ℤ) * ((Fintype.card V : ℤ) - 1) := by
    linarith
  have hsub : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by omega
  rw [← hsub] at hZ
  exact_mod_cast hZ

private lemma min_card_le_of_two_color_cut {V : Type*}
    (C : SimpleGraph.TopEdgeLabeling V (Fin 2)) (m : ℕ) (c : Fin 2)
    (hno : ∀ c' : Fin 2, ∀ H : (C.labelGraph c').Subgraph, ¬ H.coe.IsVertexConnected (m + 1))
    {A B : Finset V} (hAB : Disjoint A B)
    (hno_adj : ∀ a ∈ A, ∀ b ∈ B, ¬ (C.labelGraph c).Adj a b) :
    min A.card B.card ≤ m := by
  classical
  by_contra hlt
  have hA : m + 1 ≤ A.card := by omega
  have hB : m + 1 ≤ B.card := by omega
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hB
  let eqA : Fin (m + 1) ≃ A' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA'card])).symm
  let eqB : Fin (m + 1) ≃ B' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'card])).symm
  let eA : Fin (m + 1) ↪ V := eqA.toEmbedding.trans (Function.Embedding.subtype (· ∈ A'))
  let eB : Fin (m + 1) ↪ V := eqB.toEmbedding.trans (Function.Embedding.subtype (· ∈ B'))
  let c' : Fin 2 := 1 - c
  let K := _root_.completeBipartiteGraph (Fin (m + 1)) (Fin (m + 1))
  let f : Fin (m + 1) ⊕ Fin (m + 1) → V := Sum.elim eA eB
  have ha_mem : ∀ a : Fin (m + 1), f (Sum.inl a) ∈ A := fun a ↦ hA'sub (eqA a).2
  have hb_mem : ∀ b : Fin (m + 1), f (Sum.inr b) ∈ B := fun b ↦ hB'sub (eqB b).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    cases x <;> cases y
    · exact congrArg Sum.inl (eA.injective hxy)
    · exact False.elim (Finset.disjoint_left.mp hAB (ha_mem _) (hxy ▸ hb_mem _))
    · exact False.elim (Finset.disjoint_left.mp hAB (ha_mem _) (hxy.symm ▸ hb_mem _))
    · exact congrArg Sum.inr (eB.injective hxy)
  have hadj_cross : ∀ (a b : Fin (m + 1)),
      (C.labelGraph c').Adj (f (Sum.inl a)) (f (Sum.inr b)) := by
    intro a b
    have ha := ha_mem a
    have hb := hb_mem b
    have hne : f (Sum.inl a) ≠ f (Sum.inr b) :=
      fun heq ↦ Finset.disjoint_left.mp hAB ha (heq ▸ hb)
    have hnot : ¬ (C.labelGraph c).Adj (f (Sum.inl a)) (f (Sum.inr b)) := hno_adj _ ha _ hb
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hnot ⊢
    refine ⟨hne, ?_⟩
    have hne_col : C.get (f (Sum.inl a)) (f (Sum.inr b)) hne ≠ c :=
      fun hcol ↦ hnot ⟨hne, hcol⟩
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ ↦ by
      cases x with
      | zero => exact Or.inl rfl
      | succ x' => exact Or.inr (Fin.ext (by change x' + 1 = 1; omega))
    rcases hfin2 c with rfl | rfl <;>
      rcases hfin2 (C.get (f (Sum.inl a)) (f (Sum.inr b)) hne) with hcol | hcol <;>
      simp_all [c']
  let hf_hom : K →g C.labelGraph c' :=
    { toFun := f
      map_rel' := by
        intro x y hxy
        cases x with
        | inl a =>
          cases y with
          | inl a' => simp [K] at hxy
          | inr b => exact hadj_cross a b
        | inr b =>
          cases y with
          | inl a => exact (hadj_cross a b).symm
          | inr b' => simp [K] at hxy }
  have hcopy : K ⊑ C.labelGraph c' := ⟨hf_hom.toCopy hf_inj⟩
  obtain ⟨H, ⟨e⟩⟩ := SimpleGraph.isContained_iff_exists_iso_subgraph.mp hcopy
  exact hno c' H ((e.isVertexConnected_iff).mpr (matula_completeBipartiteGraph_isVertexConnected m))

private lemma two_color_card_edgeFinset_six_le_g6 :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (C : SimpleGraph.TopEdgeLabeling V (Fin 2)) (m : ℕ),
      1 ≤ m → Fintype.card V = n →
      (∀ c : Fin 2, ∀ H : (C.labelGraph c).Subgraph, ¬ H.coe.IsVertexConnected (m + 1)) →
      ∀ c : Fin 2, 6 * ((C.labelGraph c).edgeFinset.card : ℤ) ≤ g6 m n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ C m hm hn hno c
    classical
    by_cases hsmall : n ≤ m + 1
    · have htop := intCast_card_edgeFinset_top (C.labelGraph c)
      rw [hn] at htop
      have hg6 : g6 m n = 3 * (n : ℤ) * ((n : ℤ) - 1) := by
        dsimp only [g6]
        split_ifs with h1 h2
        · rfl
        · have heq : n = m + 1 := by omega
          subst heq
          push_cast
          ring
        · exfalso; omega
      linarith
    · have hcard : m + 2 ≤ Fintype.card V := by omega
      obtain ⟨S, A, B, hSA, hSB, hAB, huniv, hScard, hApos, hBpos, hno_adj⟩ :=
        exists_cut_partition_of_no_vertexConnected (C.labelGraph c) m hcard (hno c)
      have hmin_le : min A.card B.card ≤ m :=
        min_card_le_of_two_color_cut C m c hno hAB hno_adj
      have hVsum : S.card + A.card + B.card = n := by
        rw [← Finset.card_union_of_disjoint hSA,
          ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          huniv, Finset.card_univ, hn]
      wlog hab : A.card ≤ B.card generalizing A B
      · have hba : B.card ≤ A.card := by omega
        have huniv' : S ∪ B ∪ A = Finset.univ := by
          rw [← huniv]; ext x; simp only [Finset.mem_union]; tauto
        have hno_adj' : ∀ b ∈ B, ∀ a ∈ A, ¬ (C.labelGraph c).Adj b a := fun b hb a ha hadj ↦
          hno_adj a ha b hb hadj.symm
        exact this B A hSB hSA hAB.symm huniv' hBpos hApos hno_adj'
          (by simpa [min_comm] using hmin_le) (by omega) hba
      have ham : A.card ≤ m := by omega
      let VS : Finset V := B ∪ S
      have hVS_card : Fintype.card (VS : Set V) = B.card + S.card :=
        (Fintype.card_coe VS).trans (Finset.card_union_of_disjoint hSB.symm)
      let CV := C.pullback (Function.Embedding.subtype (· ∈ (VS : Set V)))
      have hnoCV : ∀ c' : Fin 2, ∀ H : (CV.labelGraph c').Subgraph,
          ¬ H.coe.IsVertexConnected (m + 1) := by
        intro c' H hH
        have hemb : CV.labelGraph c' ↪g C.labelGraph c' :=
          { toEmbedding := Function.Embedding.subtype _
            map_rel_iff' := by rw [labelGraph_pullback_eq_induce]; exact Iff.rfl }
        obtain ⟨K, hK⟩ := subgraph_isVertexConnected_of_embedding hemb H (ℓ := m + 1)
          (by rw [Nat.cast_add, Nat.cast_one]; exact hH)
        exact hno c' K (by simpa using hK)
      have hIH_V := ih (B.card + S.card) (by omega) CV m hm hVS_card hnoCV c
      have hcard_V_eq : (CV.labelGraph c).edgeFinset.card =
          ((C.labelGraph c).induce (VS : Set V)).edgeFinset.card :=
        SimpleGraph.Iso.card_edgeFinset_eq
          { toEquiv := Equiv.refl _
            map_rel_iff' := by rw [labelGraph_pullback_eq_induce]; exact Iff.rfl }
      rw [hcard_V_eq] at hIH_V
      have h6cut := six_cut_side_bound (C.labelGraph c) huniv hno_adj
      have hstep := g6_step m n S.card A.card B.card (by omega) hScard hApos hab
        (by omega : A.card + B.card + S.card = n) ham
      linarith

/-- Refined 2-color extremal edge bound: if a 2-edge-coloring of the complete graph on `n ≥ 2m + 1`
vertices has no monochromatic `(m + 1)`-vertex-connected subgraph in either color (`m ≥ 1`), then
each color class satisfies `6 * e_c ≤ (9 * m - 3) * n - 8 * m^2 + 2`. -/
theorem matula_two_color_card_edgeFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph.TopEdgeLabeling V (Fin 2)) {m : ℕ} (hm : 1 ≤ m)
    (hV : 2 * m + 1 ≤ Fintype.card V)
    (hno : ∀ c : Fin 2, ∀ H : (C.labelGraph c).Subgraph, ¬ H.coe.IsVertexConnected (m + 1))
    (c : Fin 2) :
    6 * ((C.labelGraph c).edgeFinset.card : ℤ) ≤
      (9 * (m : ℤ) - 3) * (Fintype.card V : ℤ) - 8 * (m : ℤ) ^ 2 + 2 := by
  have hle := two_color_card_edgeFinset_six_le_g6 (Fintype.card V) C m hm rfl hno c
  have hg6 : g6 m (Fintype.card V) =
      (9 * (m : ℤ) - 3) * (Fintype.card V : ℤ) - 8 * (m : ℤ) ^ 2 + 2 := by
    dsimp only [g6]
    split_ifs with h1 h2
    · exfalso; omega
    · exfalso; omega
    · rfl
  rwa [hg6] at hle

/-! ### 4. Walecki Zig-Zag Lower Bound Coloring -/

private def waleckiDelta (k : ℕ) (i : Fin k) (u : Fin (2 * k)) : ℕ :=
  (u.1 + 2 * k - i.1) % (2 * k)

private def waleckiPos (k : ℕ) (i : Fin k) (u : Fin (2 * k)) : ℕ :=
  let d := waleckiDelta k i u
  if d = 0 then 0
  else if d ≤ k then 2 * d - 1
  else 2 * (2 * k - d)

private lemma waleckiDelta_lt {k : ℕ} (hk : 1 ≤ k) (i : Fin k) (u : Fin (2 * k)) :
    waleckiDelta k i u < 2 * k :=
  Nat.mod_lt _ (by omega)

private lemma waleckiDelta_inj {k : ℕ} (i : Fin k) :
    Function.Injective (waleckiDelta k i) := by
  intro u v huv
  dsimp only [waleckiDelta] at huv
  have hu : u.1 < 2 * k := u.isLt
  have hv : v.1 < 2 * k := v.isLt
  have hi : i.1 < k := i.isLt
  by_cases hiu : i.1 ≤ u.1 <;> by_cases hiv : i.1 ≤ v.1
  · have h1 : (u.1 + 2 * k - i.1) % (2 * k) = u.1 - i.1 := by
      have : u.1 + 2 * k - i.1 = 2 * k + (u.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (v.1 + 2 * k - i.1) % (2 * k) = v.1 - i.1 := by
      have : v.1 + 2 * k - i.1 = 2 * k + (v.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact Fin.ext (by omega)
  · have h1 : (u.1 + 2 * k - i.1) % (2 * k) = u.1 - i.1 := by
      have : u.1 + 2 * k - i.1 = 2 * k + (u.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have h2 : (v.1 + 2 * k - i.1) % (2 * k) = v.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    exfalso; omega
  · have h1 : (u.1 + 2 * k - i.1) % (2 * k) = u.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (v.1 + 2 * k - i.1) % (2 * k) = v.1 - i.1 := by
      have : v.1 + 2 * k - i.1 = 2 * k + (v.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exfalso; omega
  · have h1 : (u.1 + 2 * k - i.1) % (2 * k) = u.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (v.1 + 2 * k - i.1) % (2 * k) = v.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    exact Fin.ext (by omega)

private lemma waleckiPos_inj {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    Function.Injective (waleckiPos k i) := by
  intro u v huv
  dsimp only [waleckiPos] at huv
  have hdu := waleckiDelta_lt hk i u
  have hdv := waleckiDelta_lt hk i v
  apply waleckiDelta_inj i
  split_ifs at huv <;> omega

private lemma walecki_mod_iff_pos_endpoint (k : ℕ) (hk : 1 ≤ k) (i : Fin k) (u : Fin (2 * k)) :
    u.1 % k = i.1 ↔ waleckiPos k i u = 0 ∨ waleckiPos k i u = 2 * k - 1 := by
  dsimp only [waleckiPos, waleckiDelta]
  have hu : u.1 < 2 * k := u.isLt
  have hi : i.1 < k := i.isLt
  by_cases hiu : i.1 ≤ u.1
  · have hmod : (u.1 + 2 * k - i.1) % (2 * k) = u.1 - i.1 := by
      have : u.1 + 2 * k - i.1 = 2 * k + (u.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod]
    by_cases huk : u.1 < k
    · have hum : u.1 % k = u.1 := Nat.mod_eq_of_lt huk
      rw [hum]
      split_ifs <;> omega
    · have hum : u.1 % k = u.1 - k := by
        have h1 : (k + (u.1 - k)) % k = u.1 - k := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rwa [show k + (u.1 - k) = u.1 by omega] at h1
      rw [hum]
      split_ifs <;> omega
  · have hmod : (u.1 + 2 * k - i.1) % (2 * k) = u.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    have hum : u.1 % k = u.1 := Nat.mod_eq_of_lt (by omega)
    rw [hum]
    split_ifs <;> omega

private lemma walecki_cross_step (k : ℕ) (i : Fin k) (u v : Fin (2 * k))
    (huv : u ≠ v) (hc : (u.1 + v.1) % (2 * k) / 2 = i.1) :
    waleckiPos k i u + 1 = waleckiPos k i v ∨ waleckiPos k i v + 1 = waleckiPos k i u := by
  dsimp only [waleckiPos, waleckiDelta]
  have hu : u.1 < 2 * k := u.isLt
  have hv : v.1 < 2 * k := v.isLt
  have hi : i.1 < k := i.isLt
  have huv_nat : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
  have hsum_mod : (u.1 + v.1) % (2 * k) = 2 * i.1 ∨ (u.1 + v.1) % (2 * k) = 2 * i.1 + 1 := by
    omega
  have hmod_uv_eq : (u.1 + v.1) % (2 * k) =
      if u.1 + v.1 < 2 * k then u.1 + v.1 else u.1 + v.1 - 2 * k := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have h1 : (2 * k + (u.1 + v.1 - 2 * k)) % (2 * k) = u.1 + v.1 - 2 * k := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rwa [show 2 * k + (u.1 + v.1 - 2 * k) = u.1 + v.1 by omega] at h1
  rw [hmod_uv_eq] at hsum_mod
  by_cases hiu : i.1 ≤ u.1 <;> by_cases hiv : i.1 ≤ v.1
  · have hdu : (u.1 + 2 * k - i.1) % (2 * k) = u.1 - i.1 := by
      have : u.1 + 2 * k - i.1 = 2 * k + (u.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hdv : (v.1 + 2 * k - i.1) % (2 * k) = v.1 - i.1 := by
      have : v.1 + 2 * k - i.1 = 2 * k + (v.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hdu, hdv]
    split_ifs at hsum_mod ⊢ <;> omega
  · have hdu : (u.1 + 2 * k - i.1) % (2 * k) = u.1 - i.1 := by
      have : u.1 + 2 * k - i.1 = 2 * k + (u.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hdv : (v.1 + 2 * k - i.1) % (2 * k) = v.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    simp only [hdu, hdv]
    split_ifs at hsum_mod ⊢ <;> omega
  · have hdu : (u.1 + 2 * k - i.1) % (2 * k) = u.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    have hdv : (v.1 + 2 * k - i.1) % (2 * k) = v.1 - i.1 := by
      have : v.1 + 2 * k - i.1 = 2 * k + (v.1 - i.1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hdu, hdv]
    split_ifs at hsum_mod ⊢ <;> omega
  · have hdu : (u.1 + 2 * k - i.1) % (2 * k) = u.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    have hdv : (v.1 + 2 * k - i.1) % (2 * k) = v.1 + 2 * k - i.1 := Nat.mod_eq_of_lt (by omega)
    simp only [hdu, hdv]
    split_ifs at hsum_mod ⊢ <;> omega

private def waleckiColor (k m : ℕ) (hk : 1 ≤ k) :
    SimpleGraph.TopEdgeLabeling (Fin (2 * k) × Fin m) (Fin k) :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      if x.1 = y.1 then ⟨x.1.1 % k, Nat.mod_lt _ hk⟩
      else ⟨(x.1.1 + y.1.1) % (2 * k) / 2,
        Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by omega))⟩)
    (by
      intro x y h
      by_cases heq : x.1 = y.1
      · simp [heq]
      · have heq' : y.1 ≠ x.1 := Ne.symm heq
        simp [heq, heq', add_comm])

private lemma waleckiColor_adj_spec {k m : ℕ} (hk : 1 ≤ k) (i : Fin k)
    {x y : Fin (2 * k) × Fin m} (hadj : ((waleckiColor k m hk).labelGraph i).Adj x y) :
    (x.1 = y.1 ∧ (waleckiPos k i x.1 = 0 ∨ waleckiPos k i x.1 = 2 * k - 1)) ∨
      (waleckiPos k i x.1 + 1 = waleckiPos k i y.1 ∨
        waleckiPos k i y.1 + 1 = waleckiPos k i x.1) := by
  rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
  obtain ⟨hne, hget⟩ := hadj
  dsimp only [waleckiColor] at hget
  rw [SimpleGraph.EdgeLabeling.get_mk] at hget
  by_cases hfst : x.1 = y.1
  · rw [ite_eq_left hfst] at hget
    have hmod : x.1.1 % k = i.1 := by simpa [Fin.ext_iff] using hget
    exact Or.inl ⟨hfst, (walecki_mod_iff_pos_endpoint k hk i x.1).mp hmod⟩
  · rw [ite_eq_right hfst] at hget
    have hdiv : (x.1.1 + y.1.1) % (2 * k) / 2 = i.1 := by simpa [Fin.ext_iff] using hget
    exact Or.inr (walecki_cross_step k i x.1 y.1 hfst hdiv)

private lemma waleckiColor_no_vertexConnected {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (i : Fin k)
    (H : ((waleckiColor k m (by omega)).labelGraph i).Subgraph) :
    ¬ H.coe.IsVertexConnected (m + 1 : ℕ) := by
  classical
  have hk1 : 1 ≤ k := by omega
  intro hH
  have hcard : m + 2 ≤ Nat.card H.verts := by
    simpa [Nat.add_assoc] using hH.add_one_le_natCard
  have hcardF : m + 2 ≤ (Finset.univ : Finset H.verts).card := by
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hne : (Finset.univ : Finset H.verts).Nonempty := by
    rw [Finset.card_pos.symm]; omega
  let posFin : H.verts → ℕ := fun v ↦ waleckiPos k i v.1.1
  let P : Finset ℕ := (Finset.univ : Finset H.verts).image posFin
  have hPne : P.Nonempty := hne.image posFin
  let pmin := P.min' hPne
  let pmax := P.max' hPne
  obtain ⟨vmin, _, hvmin⟩ := Finset.mem_image.mp (Finset.min'_mem P hPne)
  obtain ⟨vmax, _, hvmax⟩ := Finset.mem_image.mp (Finset.max'_mem P hPne)
  have hbounds : ∀ v : H.verts, pmin ≤ posFin v ∧ posFin v ≤ pmax := fun v ↦
    ⟨Finset.min'_le P _ (Finset.mem_image_of_mem posFin (Finset.mem_univ v)),
      Finset.le_max' P _ (Finset.mem_image_of_mem posFin (Finset.mem_univ v))⟩
  have hlt : pmin < pmax := by
    have hle : pmin ≤ pmax := Finset.min'_le P pmax (Finset.max'_mem P hPne)
    by_contra hnot
    have heq : pmin = pmax := by omega
    have huniq : ∀ v : H.verts, v.1.1 = vmin.1.1 := fun v ↦ by
      have hv1 := hbounds v
      have hpos_eq : waleckiPos k i v.1.1 = waleckiPos k i vmin.1.1 := by
        change posFin v = posFin vmin
        omega
      exact waleckiPos_inj hk1 i hpos_eq
    let φ : H.verts → Fin m := fun v ↦ v.1.2
    have hφ_inj : Function.Injective φ := fun v w hvw ↦
      Subtype.ext (Prod.ext ((huniq v).trans (huniq w).symm) hvw)
    have hle_m : (Finset.univ : Finset H.verts).card ≤ m := by
      simpa [Finset.card_univ, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
    omega
  have hfiber_card : ∀ r : ℕ,
      ((Finset.univ : Finset H.verts).filter fun v ↦ posFin v = r).card ≤ m := by
    intro r
    let S_r := (Finset.univ : Finset H.verts).filter fun v ↦ posFin v = r
    let φ : S_r → Fin m := fun v ↦ v.1.1.2
    have hφ_inj : Function.Injective φ := by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
      have hv_eq : posFin v = r := (Finset.mem_filter.mp hv).2
      have hw_eq : posFin w = r := (Finset.mem_filter.mp hw).2
      have hfst : v.1.1 = w.1.1 := waleckiPos_inj hk1 i (hv_eq.trans hw_eq.symm)
      exact Subtype.ext (Subtype.ext (Prod.ext hfst hvw))
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective φ hφ_inj
  rw [SimpleGraph.isVertexConnected_iff] at hH
  by_cases hgap : pmin + 2 ≤ pmax
  · let Sfin : Finset H.verts := (Finset.univ : Finset H.verts).filter fun v ↦ posFin v = pmin + 1
    have hS_lt : (Sfin : Set H.verts).encard < ((m + 1 : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (hfiber_card (pmin + 1)))
    have hpre := hH.2 hS_lt
    have hvmin_nS : vmin ∉ (Sfin : Set H.verts) := by
      intro hmem
      have hvm : posFin vmin = pmin + 1 := by simpa [Sfin] using hmem
      omega
    have hvmax_nS : vmax ∉ (Sfin : Set H.verts) := by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Sfin, hvmax]
      omega
    obtain ⟨w⟩ := hpre ⟨vmin, hvmin_nS⟩ ⟨vmax, hvmax_nS⟩
    have hstay : ∀ {a b : ↥(Sfin : Set H.verts)ᶜ},
        (H.coe.induce (Sfin : Set H.verts)ᶜ).Walk a b → posFin a.1 ≤ pmin → posFin b.1 ≤ pmin := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hx
        have hadjG : ((waleckiColor k m hk1).labelGraph i).Adj x.1.1 y.1.1 := H.adj_sub hxy
        have hspec := waleckiColor_adj_spec hk1 i hadjG
        have hy_nS : posFin y.1 ≠ pmin + 1 := by simpa [Sfin] using y.2
        have hy_le : posFin y.1 ≤ pmin := by
          rcases hspec with ⟨hfst, _⟩ | (hstep | hstep)
          · change waleckiPos k i y.1.1.1 ≤ pmin; rw [← hfst]; exact hx
          · change waleckiPos k i y.1.1.1 ≤ pmin
            have hx' : waleckiPos k i x.1.1.1 ≤ pmin := hx
            have hy_ne : waleckiPos k i y.1.1.1 ≠ pmin + 1 := hy_nS
            omega
          · change waleckiPos k i y.1.1.1 ≤ pmin
            have hx' : waleckiPos k i x.1.1.1 ≤ pmin := hx
            omega
        exact ih hy_le
    have hbad : posFin vmax ≤ pmin := hstay w (by rw [hvmin])
    omega
  · have hpmax_eq : pmax = pmin + 1 := by omega
    have hnot_both : ¬ ((pmin = 0 ∨ pmin = 2 * k - 1) ∧ (pmax = 0 ∨ pmax = 2 * k - 1)) := by
      omega
    have hpick : ∃ r q : ℕ, (r = pmin ∧ q = pmax ∨ r = pmax ∧ q = pmin) ∧
        r ≠ 0 ∧ r ≠ 2 * k - 1 := by
      by_cases hr1 : pmin = 0 ∨ pmin = 2 * k - 1
      · refine ⟨pmax, pmin, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
        · intro h; exact hnot_both ⟨hr1, Or.inl h⟩
        · intro h; exact hnot_both ⟨hr1, Or.inr h⟩
      · push Not at hr1
        exact ⟨pmin, pmax, Or.inl ⟨rfl, rfl⟩, hr1.1, hr1.2⟩
    obtain ⟨r, q, hrq, hr0, hr_end⟩ := hpick
    let Sfin : Finset H.verts := (Finset.univ : Finset H.verts).filter fun v ↦ posFin v = q
    have hS_lt : (Sfin : Set H.verts).encard < ((m + 1 : ℕ) : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (hfiber_card q))
    have hpre := hH.2 hS_lt
    have hcompl_card : (Finset.univ \ Sfin).card ≥ 2 := by
      have hle : Sfin.card ≤ m := hfiber_card q
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Sfin).card)
    have hpos_r : ∀ z : H.verts, z ∉ Sfin → posFin z = r := by
      intro z hz
      have hz_ne : posFin z ≠ q := by simpa [Sfin] using hz
      have hbz := hbounds z
      rcases hrq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨w⟩ := hpre ⟨y₁, (Finset.mem_sdiff.mp hy₁).2⟩ ⟨y₂, (Finset.mem_sdiff.mp hy₂).2⟩
    have hstay : ∀ {a b : ↥(Sfin : Set H.verts)ᶜ},
        (H.coe.induce (Sfin : Set H.verts)ᶜ).Walk a b → a = b := by
      intro a b q'
      induction q' with
      | nil => rfl
      | @cons x y z hxy _ _ =>
        exfalso
        have hadjG : ((waleckiColor k m hk1).labelGraph i).Adj x.1.1 y.1.1 := H.adj_sub hxy
        have hspec := waleckiColor_adj_spec hk1 i hadjG
        have hx_r : posFin x.1 = r := hpos_r x.1 x.2
        have hy_r : posFin y.1 = r := hpos_r y.1 y.2
        rcases hspec with ⟨_, h0 | hend⟩ | (hstep | hstep)
        · exact hr0 (hx_r.symm.trans h0)
        · exact hr_end (hx_r.symm.trans hend)
        · change waleckiPos k i x.1.1.1 + 1 = waleckiPos k i y.1.1.1 at hstep
          change waleckiPos k i x.1.1.1 = r at hx_r
          change waleckiPos k i y.1.1.1 = r at hy_r
          omega
        · change waleckiPos k i y.1.1.1 + 1 = waleckiPos k i x.1.1.1 at hstep
          change waleckiPos k i x.1.1.1 = r at hx_r
          change waleckiPos k i y.1.1.1 = r at hy_r
          omega
    exact hy_ne (congrArg Subtype.val (hstay w))

/-- General lower bound coloring: for `k ≥ 2`, `ℓ ≥ 2`, and `n ≤ 2 * k * (ℓ - 1)`, there exists
a `k`-edge-coloring of `K_n` containing no monochromatic `ℓ`-vertex-connected subgraph. -/
theorem matula_exists_topEdgeLabeling_not_isVertexConnected_of_le
    {k ℓ n : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (hn : n ≤ 2 * k * (ℓ - 1)) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      ∀ i : Fin k, ∀ H : (C.labelGraph i).Subgraph, ¬ H.coe.IsVertexConnected ℓ := by
  classical
  let m := ℓ - 1
  have hm : 1 ≤ m := by omega
  let e : Fin (2 * k * m) ≃ Fin (2 * k) × Fin m :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod])).symm
  let emb : Fin n ↪ Fin (2 * k) × Fin m := (Fin.castLEEmb hn).trans e.toEmbedding
  let C0 := waleckiColor k m (by omega)
  refine ⟨C0.pullback emb, fun i H hH ↦ ?_⟩
  have hemb_graph : (C0.pullback emb).labelGraph i ↪g C0.labelGraph i :=
    { toEmbedding := emb
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨hxy, hget⟩ ↦ ⟨fun h ↦ hxy (congrArg emb h), hget⟩,
          fun ⟨hxy, hget⟩ ↦ ⟨emb.injective.ne hxy, hget⟩⟩ }
  obtain ⟨K, hK⟩ := subgraph_isVertexConnected_of_embedding hemb_graph H hH
  have hK' : K.coe.IsVertexConnected (m + 1 : ℕ) := by convert hK; omega
  exact waleckiColor_no_vertexConnected hk hm i K hK'

/-- Containment form of `matula_exists_topEdgeLabeling_not_isVertexConnected_of_le`. -/
theorem matula_exists_topEdgeLabeling_free_of_le
    {k ℓ n : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) (hn : n ≤ 2 * k * (ℓ - 1)) :
    ∃ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      ∀ i : Fin k, ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
        H.IsVertexConnected ℓ → ¬ (H ⊑ C.labelGraph i) := by
  obtain ⟨C, hC⟩ := matula_exists_topEdgeLabeling_not_isVertexConnected_of_le hk hℓ hn
  refine ⟨C, fun i m H hH hsub ↦ ?_⟩
  obtain ⟨K, hK⟩ :=
    (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).2
      ⟨m, H, hH, hsub⟩
  exact hC i K hK

/-! ### 5. Ramsey Upper Bounds (Coloring Forms) -/

private lemma sum_edgeFinset_labelGraph_eq {V K : Type*} [Fintype V] [Fintype K]
    [DecidableEq V] [DecidableEq K] (C : SimpleGraph.TopEdgeLabeling V K) :
    ∑ i : K, (C.labelGraph i).edgeFinset.card = (Fintype.card V).choose 2 := by
  have hpart : (⊤ : SimpleGraph V).edgeFinset =
      Finset.univ.biUnion fun i : K ↦ (C.labelGraph i).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj,
        Finset.mem_biUnion, Finset.mem_univ, true_and,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj]
      exact ⟨fun hne ↦ ⟨C.get x y hne, hne, rfl⟩, fun ⟨_, hne, _⟩ ↦ hne⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset K)
      fun i : K ↦ (C.labelGraph i).edgeFinset := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V), hpart,
    Finset.card_biUnion hdisj]

/-- General multicolor Ramsey upper bound (coloring form): for `k ≥ 1`, `ℓ ≥ 2`, and every
`n` satisfying `(10 / 3) * k * (ℓ - 1) ≤ n`, every `k`-edge-coloring of `K_n` contains a
monochromatic `ℓ`-vertex-connected subgraph. -/
theorem matula_ramsey_upper_of_le {k ℓ n : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (hn : ((10 : ℝ) / 3) * (k : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      ∃ (i : Fin k) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ := by
  classical
  intro C
  by_contra hno
  push Not at hno
  let m := ℓ - 1
  have hm : 1 ≤ m := by omega
  have hℓeq : m + 1 = ℓ := by omega
  have hn_ge2 : 2 ≤ n := by
    have h4 : (10 : ℝ) / 3 * 1 * 1 ≤ ((10 : ℝ) / 3) * (k : ℝ) * (m : ℝ) := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hnR : (3 : ℝ) < (n : ℝ) := by linarith
    by_contra hlt
    have : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    linarith
  have hbound : ∀ i : Fin k, 3 * (C.labelGraph i).edgeFinset.card < 5 * m * (n - 1) := by
    intro i
    have hno' : ∀ H : (C.labelGraph i).Subgraph, ¬ H.coe.IsVertexConnected (m + 1) :=
      fun H hH ↦ hno i H (hℓeq ▸ hH)
    simpa [Fintype.card_fin] using
      matula_card_edgeFinset_lt (C.labelGraph i) hm
        (by simpa [Fintype.card_fin] using hn_ge2) hno'
  have hsum_lt : 3 * (∑ i : Fin k, (C.labelGraph i).edgeFinset.card) <
      k * (5 * m * (n - 1)) := by
    rw [Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fin.pos_iff_nonempty.mp hk
    calc ∑ i : Fin k, 3 * (C.labelGraph i).edgeFinset.card
        < ∑ _i : Fin k, 5 * m * (n - 1) :=
            Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hbound i
      _ = k * (5 * m * (n - 1)) := by simp [Finset.sum_const, Fintype.card_fin]
  have hsum_eq := sum_edgeFinset_labelGraph_eq C
  rw [Fintype.card_fin] at hsum_eq
  rw [hsum_eq] at hsum_lt
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h2mul : 2 * (3 * n.choose 2) < 2 * (k * (5 * m * (n - 1))) :=
    Nat.mul_lt_mul_of_pos_left hsum_lt (by norm_num)
  have h3n : 3 * n * (n - 1) < (10 * k * m) * (n - 1) := by
    calc 3 * n * (n - 1) = 3 * (n * (n - 1)) := by ring
      _ = 3 * (2 * n.choose 2) := by rw [h2]
      _ = 2 * (3 * n.choose 2) := by ring
      _ < 2 * (k * (5 * m * (n - 1))) := h2mul
      _ = (10 * k * m) * (n - 1) := by ring
  have h3n' : 3 * n < 10 * k * m := Nat.lt_of_mul_lt_mul_right h3n
  have h3nR : (3 : ℝ) * (n : ℝ) < 10 * (k : ℝ) * (m : ℝ) := by exact_mod_cast h3n'
  linarith

/-- Containment form of `matula_ramsey_upper_of_le`. -/
theorem matula_ramsey_upper_isContained_of_le {k ℓ n : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (hn : ((10 : ℝ) / 3) * (k : ℝ) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      ∃ (i : Fin k) (r : ℕ) (H : SimpleGraph (Fin r)),
        H.IsVertexConnected ℓ ∧ H ⊑ C.labelGraph i := by
  intro C
  obtain ⟨i, H, hH⟩ := matula_ramsey_upper_of_le hk hℓ hn C
  obtain ⟨r, H', hH', hsub⟩ :=
    (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).1 ⟨H, hH⟩
  exact ⟨i, r, H', hH', hsub⟩

private lemma two_color_contradiction_of_quad_pos {n m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m + 1 ≤ n)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2))
    (hquad : 0 < 3 * (n : ℝ) ^ 2 - (18 * (m : ℝ) - 3) * (n : ℝ) + 16 * (m : ℝ) ^ 2 - 4)
    (hno : ∀ c : Fin 2, ∀ H : (C.labelGraph c).Subgraph, ¬ H.coe.IsVertexConnected (m + 1)) :
    False := by
  classical
  have h0 := matula_two_color_card_edgeFinset_le C hm (by simpa [Fintype.card_fin] using h2m) hno 0
  have h1 := matula_two_color_card_edgeFinset_le C hm (by simpa [Fintype.card_fin] using h2m) hno 1
  rw [Fintype.card_fin] at h0 h1
  have hsum := sum_edgeFinset_labelGraph_eq C
  rw [Fintype.card_fin, Fin.sum_univ_two] at hsum
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have h6sum : 6 * (n.choose 2 : ℤ) ≤
      2 * ((9 * (m : ℤ) - 3) * (n : ℤ) - 8 * (m : ℤ) ^ 2 + 2) := by
    have : ((C.labelGraph 0).edgeFinset.card : ℤ) + ((C.labelGraph 1).edgeFinset.card : ℤ) =
        (n.choose 2 : ℤ) := by exact_mod_cast hsum
    linarith
  have h6choose : 6 * (n.choose 2 : ℤ) = 3 * (n : ℤ) * ((n : ℤ) - 1) := by
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have h2Z : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      rw [← hsub]
      exact_mod_cast h2
    linarith
  rw [h6choose] at h6sum
  have hleR : 3 * (n : ℝ) * ((n : ℝ) - 1) ≤
      2 * ((9 * (m : ℝ) - 3) * (n : ℝ) - 8 * (m : ℝ) ^ 2 + 2) := by
    exact_mod_cast h6sum
  linarith

/-- Two-color Ramsey upper bound (coloring form, valid for all `ℓ ≥ 2`): whenever
`(3 + √(11 / 3)) * (ℓ - 1) ≤ n`, every 2-edge-coloring of `K_n` contains a monochromatic
`ℓ`-vertex-connected subgraph. -/
theorem matula_two_color_ramsey_upper_of_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ := by
  intro C
  by_contra hno
  push Not at hno
  let m := ℓ - 1
  have hm : 1 ≤ m := by omega
  have hℓeq : m + 1 = ℓ := by omega
  have hno' : ∀ c : Fin 2, ∀ H : (C.labelGraph c).Subgraph, ¬ H.coe.IsVertexConnected (m + 1) :=
    fun c H hH ↦ hno c H (hℓeq ▸ hH)
  have hs_gt : (1 : ℝ) < Real.sqrt (11 / 3) := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 11 / 3), Real.sqrt_nonneg (11 / 3)]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4m : (4 : ℝ) * m < (n : ℝ) := by
    have : (4 : ℝ) * m < (3 + Real.sqrt (11 / 3)) * m := by nlinarith
    linarith
  have h4m_nat : 4 * m + 1 ≤ n := by
    have hlt : 4 * m < n := by
      by_contra hle
      have : (n : ℝ) ≤ 4 * m := by exact_mod_cast (by omega : n ≤ 4 * m)
      linarith
    omega
  have h2m : 2 * m + 1 ≤ n := by omega
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
  have hsq : Real.sqrt (11 / 3) ^ 2 = 11 / 3 := Real.sq_sqrt (by positivity)
  have hnonneg : 0 ≤ ((n : ℝ) - 3 * (m : ℝ)) ^ 2 - (Real.sqrt (11 / 3) * (m : ℝ)) ^ 2 := by
    have h1 : Real.sqrt (11 / 3) * (m : ℝ) ≤ (n : ℝ) - 3 * (m : ℝ) := by linarith
    have h2 : 0 ≤ Real.sqrt (11 / 3) * (m : ℝ) := by positivity
    nlinarith
  have hquad : 0 < 3 * (n : ℝ) ^ 2 - (18 * (m : ℝ) - 3) * (n : ℝ) + 16 * (m : ℝ) ^ 2 - 4 := by
    nlinarith
  exact two_color_contradiction_of_quad_pos hm h2m C hquad hno'

/-- Sharper 2-color Ramsey upper bound (coloring form, valid for `ℓ ≥ 3`): whenever
`(3 + √(11 / 3)) * (ℓ - 1) - 1 < n`, every 2-edge-coloring of `K_n` contains a monochromatic
`ℓ`-vertex-connected subgraph. In particular, this holds at `n = ⌊(3 + √(11/3))(ℓ - 1)⌋₊`. -/
theorem matula_two_color_ramsey_upper_of_lt {ℓ n : ℕ} (hℓ : 3 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ := by
  by_cases hge : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ)
  · exact matula_two_color_ramsey_upper_of_le (by omega) hge
  · intro C
    by_contra hno
    push Not at hno
    let m := ℓ - 1
    have hm : 2 ≤ m := by omega
    have hℓeq : m + 1 = ℓ := by omega
    have hno' : ∀ c : Fin 2, ∀ H : (C.labelGraph c).Subgraph,
        ¬ H.coe.IsVertexConnected (m + 1) := fun c H hH ↦ hno c H (hℓeq ▸ hH)
    have hs_gt : (1 : ℝ) < Real.sqrt (11 / 3) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 11 / 3), Real.sqrt_nonneg (11 / 3)]
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h4m_lt : (4 : ℝ) * m - 1 < (n : ℝ) := by
      have : (4 : ℝ) * m < (3 + Real.sqrt (11 / 3)) * m := by nlinarith
      linarith
    have h4m_nat : 4 * m ≤ n := by
      by_contra hlt
      have : (n : ℝ) + 1 ≤ 4 * (m : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 4 * m)
      linarith
    have h2m : 2 * m + 1 ≤ n := by omega
    set s : ℝ := Real.sqrt (11 / 3)
    have hsq : s ^ 2 = 11 / 3 := Real.sq_sqrt (by positivity)
    set y : ℝ := (3 + s) * (m : ℝ)
    set t : ℝ := y - (n : ℝ)
    have ht0 : 0 < t := by
      have : (n : ℝ) < y := not_le.mp hge
      linarith
    have ht1 : t < 1 := by linarith
    have hs_ub : 3 * s < 53 / 8 := by
      have hs0 : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith
    have hsm_pos : 0 < s * (m : ℝ) := by positivity
    have htsm : t * (s * (m : ℝ)) < 1 * (s * (m : ℝ)) := mul_lt_mul_of_pos_right ht1 hsm_pos
    have ht_quad : -(3 : ℝ) / 4 ≤ 3 * t ^ 2 - 3 * t := by
      have : 0 ≤ 3 * (t - 1 / 2) ^ 2 := by positivity
      linarith
    have hy_root : 3 * y ^ 2 - 18 * (m : ℝ) * y + 16 * (m : ℝ) ^ 2 = 0 := by
      dsimp only [y]
      nlinarith [hsq]
    have hdiff_id : 3 * (n : ℝ) ^ 2 - (18 * (m : ℝ) - 3) * (n : ℝ) + 16 * (m : ℝ) ^ 2 - 4 =
        (3 * y ^ 2 - 18 * (m : ℝ) * y + 16 * (m : ℝ) ^ 2) +
          (3 * t ^ 2 - 3 * t) - 6 * (t * (s * (m : ℝ))) + (9 + 3 * s) * (m : ℝ) - 4 := by
      have hn_eq : (n : ℝ) = y - t := by linarith
      rw [hn_eq]
      dsimp only [y]
      ring
    have hmain : 0 < (9 - 3 * s) * (m : ℝ) - 19 / 4 := by nlinarith
    have hquad : 0 < 3 * (n : ℝ) ^ 2 - (18 * (m : ℝ) - 3) * (n : ℝ) + 16 * (m : ℝ) ^ 2 - 4 := by
      linarith
    exact two_color_contradiction_of_quad_pos (by omega) h2m C hquad hno'

/-- Containment form of `matula_two_color_ramsey_upper_of_le`. -/
theorem matula_two_color_ramsey_upper_isContained_of_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) ≤ (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (r : ℕ) (H : SimpleGraph (Fin r)),
        H.IsVertexConnected ℓ ∧ H ⊑ C.labelGraph i := by
  intro C
  obtain ⟨i, H, hH⟩ := matula_two_color_ramsey_upper_of_le hℓ hn C
  obtain ⟨r, H', hH', hsub⟩ :=
    (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).1 ⟨H, hH⟩
  exact ⟨i, r, H', hH', hsub⟩

/-- Containment form of `matula_two_color_ramsey_upper_of_lt`. -/
theorem matula_two_color_ramsey_upper_isContained_of_lt {ℓ n : ℕ} (hℓ : 3 ≤ ℓ)
    (hn : (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) - 1 < (n : ℝ)) :
    ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (r : ℕ) (H : SimpleGraph (Fin r)),
        H.IsVertexConnected ℓ ∧ H ⊑ C.labelGraph i := by
  intro C
  obtain ⟨i, H, hH⟩ := matula_two_color_ramsey_upper_of_lt hℓ hn C
  obtain ⟨r, H', hH', hsub⟩ :=
    (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).1 ⟨H, hH⟩
  exact ⟨i, r, H', hH', hsub⟩

/-! ### 6. Matula's Theorem (`sInf` / Ramsey-Number Form) -/

/-- Equivalence between the subgraph and containment `sInf` formulations of `R_k(ℱ^ℓ)`, with
or without an explicit `1 ≤ n` guard (valid for `ℓ ≥ 1`). -/
theorem matula_connectivityRamsey_sInf_eq {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    sInf {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        ∃ (i : Fin k) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ} =
      sInf {n : ℕ | ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        ∃ (i : Fin k) (r : ℕ) (H : SimpleGraph (Fin r)),
          H.IsVertexConnected ℓ ∧ H ⊑ C.labelGraph i} := by
  congr 1
  ext n
  constructor
  · rintro ⟨_, h⟩ C
    obtain ⟨i, H, hH⟩ := h C
    obtain ⟨r, H', hH', hsub⟩ :=
      (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).1 ⟨H, hH⟩
    exact ⟨i, r, H', hH', hsub⟩
  · intro h
    refine ⟨?_, fun C ↦ ?_⟩
    · by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      let C0 : SimpleGraph.TopEdgeLabeling (Fin 0) (Fin k) :=
        fun ⟨e, _⟩ ↦ isEmptyElim e
      obtain ⟨i, r, H, hH, hsub⟩ := h C0
      have hcard := hH.add_one_le_card
      have hr : r ≤ 0 := by
        obtain ⟨f⟩ := hsub
        simpa using Fintype.card_le_of_injective f.toHom f.injective
      have hr0 : r = 0 := by omega
      subst hr0
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
      have h1 : ((ℓ + 1 : ℕ) : ℕ∞) ≤ 0 := by simp at hcard
      have h2 : ℓ + 1 ≤ 0 := Nat.cast_le.mp h1
      omega
    · obtain ⟨i, r, H, hH, hsub⟩ := h C
      obtain ⟨K, hK⟩ :=
        (matula_exists_subgraph_isVertexConnected_iff_isContained (C.labelGraph i) ℓ).2
          ⟨r, H, hH, hsub⟩
      exact ⟨i, K, hK⟩

/-- Matula's Theorem (general `k ≥ 2`, `ℓ ≥ 2`):
`2 * k * (ℓ - 1) + 1 ≤ R_k(ℱ^ℓ) < (10 / 3) * k * (ℓ - 1) + 1`. -/
theorem matula_connectivity_ramsey_bounds {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) :
    let R := sInf {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
      ∃ (i : Fin k) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
    2 * k * (ℓ - 1) + 1 ≤ R ∧
      (R : ℝ) < ((10 : ℝ) / 3) * (k : ℝ) * ((ℓ - 1 : ℕ) : ℝ) + 1 := by
  intro R
  let S := {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
    ∃ (i : Fin k) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
  let X : ℝ := ((10 : ℝ) / 3) * (k : ℝ) * ((ℓ - 1 : ℕ) : ℝ)
  let N : ℕ := ⌈X⌉₊
  have hXpos : 0 ≤ X := by positivity
  have hXleN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hNge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < X := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hlR : (1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
      dsimp only [X]
      nlinarith
    have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 hXleN
    by_contra h0
    have : (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : N ≤ 0)
    linarith
  have hNmem : N ∈ S := ⟨hNge1, matula_ramsey_upper_of_le (by omega) hℓ hXleN⟩
  refine ⟨?_, ?_⟩
  · refine le_csInf ⟨N, hNmem⟩ fun n hn ↦ ?_
    by_contra hlt
    obtain ⟨C, hC⟩ :=
      matula_exists_topEdgeLabeling_not_isVertexConnected_of_le hk hℓ
        (by omega : n ≤ 2 * k * (ℓ - 1))
    obtain ⟨i, H, hH⟩ := hn.2 C
    exact hC i H hH
  · have hRN : (R : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sInf_le hNmem
    exact lt_of_le_of_lt hRN (Nat.ceil_lt_add_one hXpos)

/-- Matula's 2-color Theorem (`ℓ ≥ 2`):
`4 * (ℓ - 1) + 1 ≤ R_2(ℱ^ℓ) < (3 + √(11 / 3)) * (ℓ - 1) + 1`. -/
theorem matula_two_color_connectivity_ramsey_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let R := sInf {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
    4 * (ℓ - 1) + 1 ≤ R ∧
      (R : ℝ) < (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) + 1 := by
  intro R
  let S := {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
    ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
  let X : ℝ := (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ)
  let N : ℕ := ⌈X⌉₊
  have hXpos : 0 ≤ X := by positivity
  have hXleN : X ≤ (N : ℝ) := Nat.le_ceil X
  have hNge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < X := by
      have hs : 0 ≤ Real.sqrt (11 / 3) := Real.sqrt_nonneg _
      have hlR : (1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
      dsimp only [X]
      nlinarith
    have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le h1 hXleN
    by_contra h0
    have : (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : N ≤ 0)
    linarith
  have hNmem : N ∈ S := ⟨hNge1, matula_two_color_ramsey_upper_of_le hℓ hXleN⟩
  refine ⟨?_, ?_⟩
  · refine le_csInf ⟨N, hNmem⟩ fun n hn ↦ ?_
    by_contra hlt
    obtain ⟨C, hC⟩ :=
      matula_exists_topEdgeLabeling_not_isVertexConnected_of_le (le_refl 2) hℓ
        (by omega : n ≤ 2 * 2 * (ℓ - 1))
    obtain ⟨i, H, hH⟩ := hn.2 C
    exact hC i H hH
  · have hRN : (R : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sInf_le hNmem
    exact lt_of_le_of_lt hRN (Nat.ceil_lt_add_one hXpos)

/-- Sharper 2-color upper bound for `ℓ ≥ 3` without the `+ 1` slack:
`R_2(ℱ^ℓ) ≤ (3 + √(11 / 3)) * (ℓ - 1)`. -/
theorem matula_two_color_connectivity_ramsey_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    let R := sInf {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
      ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
    (R : ℝ) ≤ (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
  intro R
  let S := {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 2),
    ∃ (i : Fin 2) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ}
  let X : ℝ := (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ)
  let N : ℕ := ⌊X⌋₊
  have hX_lt : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hN_gt : X - 1 < (N : ℝ) := by linarith
  have hXpos : 0 ≤ X := by positivity
  have hN_le : (N : ℝ) ≤ X := Nat.floor_le hXpos
  have hNge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < X - 1 := by
      have hs : 0 ≤ Real.sqrt (11 / 3) := Real.sqrt_nonneg _
      have hlR : (2 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ - 1)
      dsimp only [X]
      nlinarith
    have : (1 : ℝ) < (N : ℝ) := lt_trans h1 hN_gt
    by_contra h0
    have : (N : ℝ) ≤ 0 := by exact_mod_cast (by omega : N ≤ 0)
    linarith
  have hNmem : N ∈ S := ⟨hNge1, matula_two_color_ramsey_upper_of_lt hℓ hN_gt⟩
  exact le_trans (by exact_mod_cast Nat.sInf_le hNmem) hN_le

end Papers.arxiv_2601_13944
