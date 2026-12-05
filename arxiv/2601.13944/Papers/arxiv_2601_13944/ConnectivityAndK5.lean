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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2601_13944.Defs
public import Papers.arxiv_2601_13944.MatulaConnectivity

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Connectivity Builders, Matula Ramsey Bridges, and Rainbow $P_5$ in $6$-Colored $K_5$

Reusable vertex-connectivity constructors/obstructions, bridges from Matula's bounds to
`connectivityRamseyNumber`, and the complete proof that every exact $6$-edge-coloring of $K_5$
contains a rainbow copy of $P_5$, all proved under standard Lean axioms.

## Main declarations

- Connectivity builders and obstructions: `isVertexConnected_top_nat_iff`,
  `isVertexConnected_of_bijective_hom`, `isVertexConnected_two_cycleGraph`,
  `isVertexConnected_induce_clique_join`, `isVertexConnected_induce_multipartite`,
  `isVertexConnected_induce_multipartite_of_two_le`, `isVertexConnected_completeBipartiteGraph`,
  `le_degree_of_isVertexConnected`, `three_le_card_edgeFinset_of_isVertexConnected_two`,
  `exists_subgraph_isVertexConnected_sub_one_induce_compl`, and
  `isContained_induce_compl_singleton_of_isolated`.
- Matula Ramsey-number bridges: `connectivityRamseyNumber_bounds`,
  `connectivityRamseyNumber_two_bounds`, `connectivityRamseyNumber_two_le`, and
  `gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four`.
- Small rainbow path forcing: `hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five`
  and `hasRainbowCopy_pathGraph_five_of_six_le_fin_five`.

## Source correspondence

`Gallai_Ramsey_Number_for_Connected_Graphs_5.tex`:
- `\label{Thm:Connectivity}` (lines 95–104): `connectivityRamseyNumber_bounds`,
  `connectivityRamseyNumber_two_bounds`, `connectivityRamseyNumber_two_le`.
- Section 1 (line 115): `gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four`.
- `\label{Thm:K_5}` (lines 164–166):
  `hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_13944

open Finset Function
open scoped SimpleGraph

/-! ### 1. Vertex-Connectivity Builders and Obstructions -/

section ConnectivityBuilders

/-- A complete graph on a finite vertex type `V` is `ℓ`-vertex-connected iff `ℓ + 1 ≤ |V|`. -/
theorem isVertexConnected_top_nat_iff {V : Type*} [Fintype V] {ℓ : ℕ} :
    (⊤ : SimpleGraph V).IsVertexConnected ℓ ↔ ℓ + 1 ≤ Fintype.card V := by
  rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card]
  exact_mod_cast Iff.rfl

/-- Vertex connectivity transfers along any bijective graph homomorphism. -/
theorem isVertexConnected_of_bijective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ∞} (hG : G.IsVertexConnected k) (f : G →g H) (hf : Function.Bijective f) :
    H.IsVertexConnected k := by
  let e : V ≃ W := Equiv.ofBijective f hf
  let hiso : H.comap e ≃g H := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact (iso_isVertexConnected_iff hiso).mp (hG.mono fun _ _ hadj ↦ f.map_adj hadj)

/-- Every cycle `SimpleGraph.cycleGraph n` of order `n ≥ 3` is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).IsVertexConnected 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  let c := SimpleGraph.cycleGraph.cycle m
  have hc := (SimpleGraph.cycleGraph.isCycle_cycle (n := m)).isVertexConnected_two_toSubgraph
  exact isVertexConnected_of_bijective_hom hc c.toSubgraph.hom ⟨SimpleGraph.Subgraph.hom_injective,
    fun u ↦ ⟨⟨u, c.mem_verts_toSubgraph.mpr (SimpleGraph.cycleGraph.mem_support_cycle u)⟩, rfl⟩⟩

/-- Joining a clique `A` of size `≥ a` completely to a nonempty disjoint set `B` produces an
`a`-vertex-connected induced subgraph on `A ∪ B`. -/
theorem isVertexConnected_induce_clique_join {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {A B : Finset V} {a : ℕ}
    (hdisj : Disjoint A B) (hAcard : a ≤ A.card) (hBcard : 1 ≤ B.card)
    (hAclique : G.IsClique (A : Set V))
    (hjoin : G.IsCompleteBetween (A : Set V) (B : Set V)) :
    (G.induce ((A ∪ B : Finset V) : Set V)).IsVertexConnected a := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_union_of_disjoint hdisj]
    exact_mod_cast (by omega : a + 1 ≤ A.card + B.card)
  · lift s to Finset ↑((A ∪ B : Finset V) : Set V) using
      Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top a))
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    have hex : ∃ u₀ : ↑((A ∪ B : Finset V) : Set V), u₀.1 ∈ A ∧ u₀ ∉ s := by
      by_contra! hall
      have hsub : A ⊆ s.image Subtype.val := fun u hu ↦
        Finset.mem_image.mpr ⟨⟨u, Finset.mem_union_left B hu⟩, hall _ hu, rfl⟩
      have hcard : A.card ≤ s.card := (Finset.card_le_card hsub).trans Finset.card_image_le
      omega
    obtain ⟨u₀, hu₀A, hu₀s⟩ := hex
    let u₀' : ↑(sᶜ : Set ↑((A ∪ B : Finset V) : Set V)) := ⟨u₀, hu₀s⟩
    have hreach : ∀ x : ↑(sᶜ : Set ↑((A ∪ B : Finset V) : Set V)),
        ((G.induce ((A ∪ B : Finset V) : Set V)).induce sᶜ).Reachable u₀' x := fun x ↦ by
      rcases eq_or_ne x.1.1 u₀.1 with hEq | hne
      · obtain rfl : x = u₀' := Subtype.ext (Subtype.ext hEq); exact SimpleGraph.Reachable.rfl
      · refine SimpleGraph.Adj.reachable ?_
        rcases Finset.mem_union.mp x.1.2 with hxA | hxB
        · exact hAclique hu₀A hxA hne.symm
        · exact hjoin hu₀A hxB
    exact fun x y ↦ (hreach x).symm.trans (hreach y)

/-- A complete multipartite graph on parts `parts i` (`i ∈ I`) of total size `≥ ℓ + 1` where
each part's complement has size `≥ ℓ` is `ℓ`-vertex-connected. -/
theorem isVertexConnected_induce_multipartite {V ι : Type*} [DecidableEq V]
    {G : SimpleGraph V} {ℓ : ℕ} (I : Finset ι) (parts : ι → Finset V)
    (hadj : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i ≠ j →
      G.IsCompleteBetween (parts i : Set V) (parts j : Set V))
    (hlen : ℓ + 1 ≤ (I.biUnion parts).card)
    (hcomp : ∀ i ∈ I, ℓ ≤ (I.biUnion parts).card - (parts i).card) :
    (G.induce ((I.biUnion parts : Finset V) : Set V)).IsVertexConnected ℓ := by
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hlen,
    fun s hs ↦ ?_⟩
  lift s to Finset ↑((I.biUnion parts : Finset V) : Set V) using
    Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top ℓ))
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
  intro x y
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp x.1.2
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp y.1.2
  by_cases hij : i = j
  · subst hij
    have himg_lt : (s.image Subtype.val).card < (I.biUnion parts \ parts i).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_biUnion_of_mem parts hi)]
      exact lt_of_le_of_lt Finset.card_image_le (lt_of_lt_of_le hs (hcomp i hi))
    have hnon : ((I.biUnion parts \ parts i) \ s.image Subtype.val).Nonempty :=
      Finset.sdiff_nonempty.mpr fun hle ↦ himg_lt.not_ge (Finset.card_le_card hle)
    obtain ⟨w, hw⟩ := hnon
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hw
    obtain ⟨⟨hwU, hwni⟩, hwns⟩ := hw
    have hws : (⟨w, hwU⟩ : ↑((I.biUnion parts : Finset V) : Set V)) ∉ s :=
      fun hmem ↦ hwns (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
    obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp hwU
    have hki : k ≠ i := fun h ↦ hwni (h ▸ hwk)
    let w' : ↑(sᶜ : Set ↑((I.biUnion parts : Finset V) : Set V)) := ⟨⟨w, hwU⟩, hws⟩
    have hxadj : ((G.induce ((I.biUnion parts : Finset V) : Set V)).induce sᶜ).Adj x w' :=
      hadj hi hk hki.symm hxi hwk
    have hwadj : ((G.induce ((I.biUnion parts : Finset V) : Set V)).induce sᶜ).Adj w' y :=
      hadj hk hi hki hwk hyj
    exact hxadj.reachable.trans hwadj.reachable
  · exact SimpleGraph.Adj.reachable (hadj hi hj hij hxi hyj)

/-- Convenience specialization of `isVertexConnected_induce_multipartite` when every part has at
least `2` vertices, `ℓ + 1 ≤ |S|`, and `ℓ ≤ 2 * (|I| - 1)`. -/
theorem isVertexConnected_induce_multipartite_of_two_le {V ι : Type*} [DecidableEq V]
    {G : SimpleGraph V} {ℓ : ℕ} (I : Finset ι) (parts : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint parts)
    (hadj : ∀ ⦃i j : ι⦄, i ∈ I → j ∈ I → i ≠ j →
      G.IsCompleteBetween (parts i : Set V) (parts j : Set V))
    (htwo : ∀ i ∈ I, 2 ≤ (parts i).card)
    (hlen : ℓ + 1 ≤ (I.biUnion parts).card) (hI : ℓ ≤ 2 * (I.card - 1)) :
    (G.induce ((I.biUnion parts : Finset V) : Set V)).IsVertexConnected ℓ := by
  classical
  refine isVertexConnected_induce_multipartite I parts hadj hlen fun i hi ↦ ?_
  have hsum : (I.biUnion parts).card - (parts i).card = ∑ j ∈ I.erase i, (parts j).card := by
    rw [Finset.card_biUnion hdisj, ← Finset.add_sum_erase I (fun j ↦ (parts j).card) hi]; omega
  rw [hsum]
  have hge : ∑ _j ∈ I.erase i, 2 ≤ ∑ j ∈ I.erase i, (parts j).card :=
    Finset.sum_le_sum fun j hj ↦ htwo j (Finset.mem_of_mem_erase hj)
  rw [Finset.sum_const, Finset.card_erase_of_mem hi, smul_eq_mul, mul_comm] at hge; omega

/-- `completeBipartiteGraph (Fin a) (Fin b)` is `ℓ`-vertex-connected whenever `1 ≤ ℓ`, `ℓ ≤ a`,
and `ℓ ≤ b`. -/
theorem isVertexConnected_completeBipartiteGraph {a b ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ha : ℓ ≤ a)
    (hb : ℓ ≤ b) : (completeBipartiteGraph (Fin a) (Fin b)).IsVertexConnected ℓ := by
  let parts : Fin 2 → Finset (Fin a ⊕ Fin b) := fun i ↦
    if i = 0 then Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    else Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hU : (Finset.univ : Finset (Fin 2)).biUnion parts = Finset.univ := by
    ext x; rcases x with u | v <;> simp [parts]
  have hcard : ∀ i : Fin 2, (parts i).card = if i = 0 then a else b := fun i ↦ by
    fin_cases i <;> simp [parts]
  have hadj : ∀ ⦃i j : Fin 2⦄, i ∈ (Finset.univ : Finset (Fin 2)) →
      j ∈ (Finset.univ : Finset (Fin 2)) → i ≠ j →
      (completeBipartiteGraph (Fin a) (Fin b)).IsCompleteBetween
        (parts i : Set (Fin a ⊕ Fin b)) (parts j : Set (Fin a ⊕ Fin b)) := by
    intro i j _ _ hij x hx y hy
    have hp0 : parts 0 = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := rfl
    have hp1 : parts 1 = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := rfl
    have hi0 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj0 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi0 with rfl | rfl <;> rcases hj0 with rfl | rfl
    · exact absurd rfl hij
    · rw [hp0, Finset.mem_coe, Finset.mem_map] at hx
      rw [hp1, Finset.mem_coe, Finset.mem_map] at hy
      obtain ⟨u, _, rfl⟩ := hx; obtain ⟨v, _, rfl⟩ := hy
      simp [completeBipartiteGraph_adj]
    · rw [hp1, Finset.mem_coe, Finset.mem_map] at hx
      rw [hp0, Finset.mem_coe, Finset.mem_map] at hy
      obtain ⟨u, _, rfl⟩ := hx; obtain ⟨v, _, rfl⟩ := hy
      simp [completeBipartiteGraph_adj]
    · exact absurd rfl hij
  have hconn := isVertexConnected_induce_multipartite (G := completeBipartiteGraph (Fin a) (Fin b))
    (ℓ := ℓ) Finset.univ parts hadj
    (by rw [hU, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
    (fun i _ ↦ by
      rw [hU, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard i]
      fin_cases i <;> simp <;> omega)
  let hiso : (completeBipartiteGraph (Fin a) (Fin b)).induce
      (((Finset.univ : Finset (Fin 2)).biUnion parts : Finset (Fin a ⊕ Fin b)) :
        Set (Fin a ⊕ Fin b)) ≃g completeBipartiteGraph (Fin a) (Fin b) :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp [hU]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (iso_isVertexConnected_iff hiso).mp hconn

/-- Every vertex in a finite `ℓ`-vertex-connected graph has degree at least `ℓ`. -/
theorem le_degree_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} (hG : G.IsVertexConnected ℓ) (v : V) :
    ℓ ≤ G.degree v := by
  classical
  by_contra! hlt
  let s : Set V := (G.neighborFinset v : Set V)
  have hs : s.encard < ℓ := by
    rw [Set.encard_coe_eq_coe_finsetCard, SimpleGraph.card_neighborFinset_eq_degree]
    exact_mod_cast hlt
  have hcardV : ℓ + 1 ≤ Fintype.card V := by
    have h1 := hG.add_one_le_natCard; rw [Nat.card_eq_fintype_card] at h1; exact h1
  have hnot : ∃ w : V, w ∉ insert v (G.neighborFinset v) := by
    by_contra! hall
    have hle := Finset.card_le_card (fun w _ ↦ hall w : Finset.univ ⊆ insert v (G.neighborFinset v))
    have hcard_ins := (Finset.card_insert_le v (G.neighborFinset v)).trans_eq
      (by rw [SimpleGraph.card_neighborFinset_eq_degree])
    rw [Finset.card_univ] at hle; omega
  obtain ⟨w, hw⟩ := hnot
  simp only [Finset.mem_insert, not_or] at hw
  obtain ⟨p⟩ := ((SimpleGraph.isVertexConnected_iff.mp hG).2 hs) ⟨v, by simp [s]⟩ ⟨w, hw.2⟩
  cases p with
  | nil => exact hw.1 rfl
  | @cons _ u _ hadj _ => exact u.2 ((G.mem_neighborFinset v u.1).mpr hadj)

/-- A finite `ℓ`-vertex-connected graph satisfies `ℓ * (ℓ + 1) ≤ 2 * |E(G)|`. -/
theorem mul_succ_le_two_mul_card_edgeFinset_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    (hG : G.IsVertexConnected ℓ) : ℓ * (ℓ + 1) ≤ 2 * G.edgeFinset.card := by
  classical
  have hsum : ∑ _v : V, ℓ ≤ ∑ v : V, G.degree v :=
    Finset.sum_le_sum fun v _ ↦ le_degree_of_isVertexConnected hG v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  have hcardV : ℓ + 1 ≤ Fintype.card V := by
    have h1 := hG.add_one_le_natCard; rw [Nat.card_eq_fintype_card] at h1; exact h1
  calc ℓ * (ℓ + 1) = (ℓ + 1) * ℓ := mul_comm _ _
    _ ≤ Fintype.card V * ℓ := Nat.mul_le_mul_right ℓ hcardV
    _ ≤ 2 * G.edgeFinset.card := hsum

/-- Every finite `2`-vertex-connected graph has at least `3` edges. -/
theorem three_le_card_edgeset_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hG : G.IsVertexConnected ℓ) : 3 ≤ G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hmul := mul_succ_le_two_mul_card_edgeFinset_of_isVertexConnected
    (hG.anti (by exact_mod_cast hℓ))
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- Finset form of `three_le_card_edgeset_of_isVertexConnected_two`. -/
theorem three_le_card_edgeFinset_of_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hG : G.IsVertexConnected ℓ) : 3 ≤ G.edgeFinset.card := by
  have h := three_le_card_edgeset_of_isVertexConnected_two hℓ hG
  simpa only [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] using h

/-- Deleting `v` from a graph containing an `ℓ`-vertex-connected subgraph (`1 ≤ ℓ`) leaves an
`(ℓ - 1)`-vertex-connected subgraph in `G.induce ({v}ᶜ)`. -/
theorem exists_subgraph_isVertexConnected_sub_one_induce_compl {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hH : H.IsVertexConnected ℓ) (hHG : H ⊑ G) (v : V) :
    ∃ T : (G.induce ({v}ᶜ : Set V)).Subgraph, T.coe.IsVertexConnected (ℓ - 1) := by
  obtain ⟨f⟩ := hHG
  let s : Set W := f ⁻¹' {v}
  have hs_sub : s.Subsingleton := fun _ hx _ hy ↦ f.injective (hx.trans hy.symm)
  have hs_le : s.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr hs_sub
  have hind := hH.induce_compl_of_encard_le ((Set.finite_singleton v).preimage f.injective.injOn)
    (hs_le.trans (by exact_mod_cast hℓ))
  have hanti : (H.induce sᶜ).IsVertexConnected ((ℓ - 1 : ℕ) : ℕ∞) := by
    refine hind.anti ?_
    rcases le_iff_lt_or_eq.mp hs_le with hlt | heq
    · have hs0 : s.encard = 0 := Order.lt_one_iff.mp hlt
      change ((ℓ - 1 : ℕ) : ℕ∞) ≤ (ℓ : ℕ∞) - s.encard
      rw [hs0, tsub_zero]; exact_mod_cast Nat.sub_le ℓ 1
    · change ((ℓ - 1 : ℕ) : ℕ∞) ≤ (ℓ : ℕ∞) - s.encard
      rw [heq]
      cases ℓ with
      | zero => omega
      | succ m => simp
  let g : SimpleGraph.Copy (H.induce sᶜ) (G.induce ({v}ᶜ : Set V)) :=
    ⟨⟨fun x ↦ ⟨f x.1, fun hv ↦ x.2 (by simpa [s] using hv)⟩, fun hadj ↦ f.toHom.map_adj hadj⟩,
      fun _ _ heq ↦ Subtype.ext (f.injective (congrArg Subtype.val heq))⟩
  exact ⟨g.toSubgraph, (iso_isVertexConnected_iff g.isoToSubgraph).mp hanti⟩

/-- If `v` is isolated in `G` and `1 ≤ ℓ`, any `ℓ`-vertex-connected copy in `G` embeds into
`G.induce ({v}ᶜ)`. -/
theorem isContained_induce_compl_singleton_of_isolated {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hH : H.IsVertexConnected ℓ) (hHG : H ⊑ G)
    {v : V} (hv : ∀ w : V, ¬ G.Adj v w) : H ⊑ G.induce ({v}ᶜ : Set V) := by
  obtain ⟨f⟩ := hHG
  have hconn : H.Connected := (hH.anti (by exact_mod_cast hℓ)).connected one_ne_zero
  have hcard : (2 : ℕ∞) ≤ ENat.card W :=
    (by exact_mod_cast Nat.succ_le_succ hℓ : (2 : ℕ∞) ≤ ↑ℓ + 1).trans hH.add_one_le_card
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
    have hle : ENat.card W ≤ 1 := ENat.card_le_one
    exact absurd (hcard.trans hle) (by norm_num)
  have hnot : ∀ w : W, f w ≠ v := fun w heq ↦ by
    obtain ⟨u, hu⟩ := exists_ne w
    obtain ⟨p⟩ := hconn.preconnected w u
    cases p with
    | nil => exact hu rfl
    | cons hadj _ => exact hv (f _) (heq ▸ f.toHom.map_adj hadj)
  exact ⟨⟨⟨fun w ↦ ⟨f w, hnot w⟩, fun hadj ↦ f.toHom.map_adj hadj⟩,
    fun _ _ heq ↦ f.injective (congrArg Subtype.val heq)⟩⟩

end ConnectivityBuilders

/-! ### 2. Matula Ramsey-Number Bridges on `connectivityRamseyNumber` -/

section MatulaBridges

private lemma connectivityRamseyNumber_eq_matula_sInf (k ℓ : ℕ) :
    connectivityRamseyNumber k ℓ =
      sInf {n : ℕ | 1 ≤ n ∧ ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k),
        ∃ (i : Fin k) (H : (C.labelGraph i).Subgraph), H.coe.IsVertexConnected ℓ} := by
  rw [connectivityRamseyNumber_def, familyRamseyNumber_def]
  congr 1
  ext n
  exact and_congr_right fun _ ↦ forall_congr' fun C ↦
    hasMonochromaticFamilyCopy_vertexConnectedFamily_iff (C := C) (ℓ := ℓ)

/-- Theorem 1.1, general `k ≥ 2`, `ℓ ≥ 2` on
`connectivityRamseyNumber`:
`2 * k * (ℓ - 1) + 1 ≤ connectivityRamseyNumber k ℓ < (10 / 3) * k * (ℓ - 1) + 1`. -/
theorem connectivityRamseyNumber_bounds {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ) :
    2 * k * (ℓ - 1) + 1 ≤ connectivityRamseyNumber k ℓ ∧
      (connectivityRamseyNumber k ℓ : ℝ) < ((10 : ℝ) / 3) * (k : ℝ) * ((ℓ - 1 : ℕ) : ℝ) + 1 := by
  rw [connectivityRamseyNumber_eq_matula_sInf]
  exact matula_connectivity_ramsey_bounds hk hℓ

/-- Theorem 1.1, two-color bounds (`ℓ ≥ 2`) on
`connectivityRamseyNumber`:
`4 * (ℓ - 1) + 1 ≤ connectivityRamseyNumber 2 ℓ < (3 + √(11 / 3)) * (ℓ - 1) + 1`. -/
theorem connectivityRamseyNumber_two_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    4 * (ℓ - 1) + 1 ≤ connectivityRamseyNumber 2 ℓ ∧
      (connectivityRamseyNumber 2 ℓ : ℝ) <
        (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) + 1 := by
  rw [connectivityRamseyNumber_eq_matula_sInf]
  exact matula_two_color_connectivity_ramsey_bounds hℓ

/-- Sharper two-color bound (`ℓ ≥ 3`) on `connectivityRamseyNumber`:
`connectivityRamseyNumber 2 ℓ ≤ (3 + √(11 / 3)) * (ℓ - 1)`. -/
theorem connectivityRamseyNumber_two_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    (connectivityRamseyNumber 2 ℓ : ℝ) ≤ (3 + Real.sqrt (11 / 3)) * ((ℓ - 1 : ℕ) : ℝ) := by
  rw [connectivityRamseyNumber_eq_matula_sInf]
  exact matula_two_color_connectivity_ramsey_le hℓ

/-- Nonemptiness of `vertexConnectedFamily ℓ` witnessed by `K_{ℓ + 1}`. -/
theorem exists_vertexConnectedFamily (ℓ : ℕ) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), vertexConnectedFamily ℓ H :=
  ⟨ℓ + 1, ⊤, by rw [vertexConnectedFamily_iff, isVertexConnected_top_nat_iff, Fintype.card_fin]⟩

/-- For `1 ≤ k ≤ 3` and `2 ≤ ℓ`, `gr_k(P_5 : ℱ^ℓ) = R_k(ℱ^ℓ)` since `|E(P_5)| = 4 > k` and every
`ℓ`-connected graph has at least `3 ≥ 2` edges. -/
theorem gallaiRamseyConnectivity_eq_connectivityRamseyNumber_of_lt_four {k ℓ : ℕ}
    (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hℓ : 2 ≤ ℓ) :
    gallaiRamseyConnectivity k (SimpleGraph.pathGraph 5) ℓ = connectivityRamseyNumber k ℓ := by
  rw [gallaiRamseyConnectivity_def, connectivityRamseyNumber_def]
  refine gallaiRamseyNumber_eq_familyRamseyNumber_of_lt_card_edgeFinset
    (SimpleGraph.pathGraph 5) hk1
    (by rw [card_edgeFinset_pathGraph_five]; omega)
    (exists_vertexConnectedFamily ℓ) fun m H hH ↦ ?_
  rw [vertexConnectedFamily_iff] at hH
  exact le_trans (by decide : 2 ≤ 3) (three_le_card_edgeset_of_isVertexConnected_two hℓ hH)

end MatulaBridges

/-! ### 3. Rainbow $P_5$ in Every Exact $6$-Edge-Coloring of $K_5$ -/

section Theorem21

private theorem path_edges_ne_fin {V : Type*} {v : Fin 5 → V} (hv : Function.Injective v)
    {i j : Fin 4} (hij : i ≠ j) :
    s(v i.castSucc, v i.succ) ≠ s(v j.castSucc, v j.succ) := fun h ↦ by
  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hij (Fin.castSucc_injective _ (hv h1))
  · have h1' := congrArg Fin.val (hv h1); have h2' := congrArg Fin.val (hv h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'; omega

private theorem hasRainbowCopy_pathGraph_five_of_avoiding
    {C : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 6)}
    {e : Fin 6 → (⊤ : SimpleGraph (Fin 5)).edgeSet} (he : ∀ c, C (e c) = c)
    {H : SimpleGraph (Fin 5)}
    (hH : ∀ u v (_huv : u ≠ v), H.Adj u v ↔ s(u, v) ∈ Set.range (Subtype.val ∘ e))
    {e₀ : (⊤ : SimpleGraph (Fin 5)).edgeSet} {v : Fin 5 → Fin 5} (hv : Function.Injective v)
    (hstep : ∀ i : Fin 4,
      (H.Adj (v i.castSucc) (v i.succ) ∧ s(v i.castSucc, v i.succ) ≠ (e (C e₀)).1) ∨
        s(v i.castSucc, v i.succ) = e₀.1) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [hasRainbowCopy_pathGraph_five_iff_fin]
  refine ⟨v, hv, fun i j heq ↦ ?_⟩
  by_contra hij
  have hne := path_edges_ne_fin hv hij
  have hget (k : Fin 4) (c : Fin 6) (hc : s(v k.castSucc, v k.succ) = (e c).1) :
      C.get (v k.castSucc) (v k.succ) (hv.ne k.castSucc_lt_succ.ne) = c :=
    (congrArg C (Subtype.ext hc :
      (⟨s(v k.castSucc, v k.succ), hv.ne k.castSucc_lt_succ.ne⟩ :
        (⊤ : SimpleGraph (Fin 5)).edgeSet) = e c)).trans (he c)
  have hget₀ (k : Fin 4) (hc : s(v k.castSucc, v k.succ) = e₀.1) :
      C.get (v k.castSucc) (v k.succ) (hv.ne k.castSucc_lt_succ.ne) = C e₀ :=
    congrArg C (Subtype.ext hc)
  rcases hstep i with ⟨hia, hine⟩ | hie <;> rcases hstep j with ⟨hja, hjne⟩ | hje
  · obtain ⟨c₁, hc₁⟩ := (hH _ _ (hv.ne i.castSucc_lt_succ.ne)).mp hia
    obtain ⟨c₂, hc₂⟩ := (hH _ _ (hv.ne j.castSucc_lt_succ.ne)).mp hja
    have hc12 := (hget i c₁ hc₁.symm).symm.trans (heq.trans (hget j c₂ hc₂.symm))
    exact hne (hc₁.symm.trans ((congrArg (fun c ↦ (e c).1) hc12).trans hc₂))
  · obtain ⟨c₁, hc₁⟩ := (hH _ _ (hv.ne i.castSucc_lt_succ.ne)).mp hia
    exact hine (hc₁.symm.trans (congrArg (fun c ↦ (e c).1)
      ((hget i c₁ hc₁.symm).symm.trans (heq.trans (hget₀ j hje)))))
  · obtain ⟨c₂, hc₂⟩ := (hH _ _ (hv.ne j.castSucc_lt_succ.ne)).mp hja
    exact hjne (hc₂.symm.trans (congrArg (fun c ↦ (e c).1)
      ((hget j c₂ hc₂.symm).symm.trans (heq.symm.trans (hget₀ i hie)))))
  · exact hne (hie.trans hje.symm)

private theorem hasRainbowCopy_pathGraph_five_of_H
    {C : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 6)}
    {e : Fin 6 → (⊤ : SimpleGraph (Fin 5)).edgeSet} (he : ∀ c, C (e c) = c)
    {H : SimpleGraph (Fin 5)}
    (hH : ∀ u v (_huv : u ≠ v), H.Adj u v ↔ s(u, v) ∈ Set.range (Subtype.val ∘ e))
    {v : Fin 5 → Fin 5} (hv : Function.Injective v)
    (hadj : ∀ i : Fin 4, H.Adj (v i.castSucc) (v i.succ)) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  rw [hasRainbowCopy_pathGraph_five_iff_fin]
  refine ⟨v, hv, fun i j heq ↦ ?_⟩
  by_contra hij
  obtain ⟨c₁, hc₁⟩ := (hH _ _ (hv.ne i.castSucc_lt_succ.ne)).mp (hadj i)
  obtain ⟨c₂, hc₂⟩ := (hH _ _ (hv.ne j.castSucc_lt_succ.ne)).mp (hadj j)
  have h1 : C.get (v i.castSucc) (v i.succ) (hv.ne i.castSucc_lt_succ.ne) = c₁ :=
    (congrArg C (Subtype.ext hc₁.symm)).trans (he c₁)
  have h2 : C.get (v j.castSucc) (v j.succ) (hv.ne j.castSucc_lt_succ.ne) = c₂ :=
    (congrArg C (Subtype.ext hc₂.symm)).trans (he c₂)
  exact path_edges_ne_fin hv hij
    (hc₁.symm.trans ((congrArg (fun c ↦ (e c).1) (h1.symm.trans (heq.trans h2))).trans hc₂))

private theorem card_edgeFinset_filter_mem_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (H.edgeFinset.filter (v ∈ ·)).card = H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    exact Finset.mem_filter.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr ((H.mem_neighborFinset v w).mp hw), Sym2.mem_mk_left v w⟩
  · intro w₁ hw₁ w₂ _ h
    rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨_, h''⟩
    · exact h'
    · exact ((H.ne_of_adj ((H.mem_neighborFinset v w₁).mp hw₁)) h''.symm).elim
  · intro ed hed
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hed
    induction ed using Sym2.inductionOn with | hf a b =>
    rcases Sym2.mem_iff.mp hed.2 with rfl | rfl
    · exact ⟨b, (H.mem_neighborFinset _ _).mpr hed.1, rfl⟩
    · exact ⟨a, (H.mem_neighborFinset _ _).mpr hed.1.symm, Sym2.eq_swap⟩

/-- Theorem 2.1: every exact $6$-edge-coloring of $K_5$ contains a rainbow copy
of $P_5$ (`SimpleGraph.pathGraph 5`). -/
theorem hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five
    (C : SimpleGraph.TopEdgeLabeling (Fin 5) (Fin 6)) (hC : IsExactEdgeLabeling C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  classical
  rw [isExactEdgeLabeling_iff] at hC
  let e : Fin 6 → (⊤ : SimpleGraph (Fin 5)).edgeSet := fun c ↦ (hC c).choose
  have he : ∀ c, C (e c) = c := fun c ↦ (hC c).choose_spec
  have he_inj : Function.Injective (Subtype.val ∘ e) := fun c₁ c₂ h ↦ by
    have hsub : e c₁ = e c₂ := Subtype.ext h; rw [← he c₁, ← he c₂, hsub]
  let H : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet (Set.range (Subtype.val ∘ e))
  have hH_edge : H.edgeSet = Set.range (Subtype.val ∘ e) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]; ext ed
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    rintro ⟨c, rfl⟩; exact (⊤ : SimpleGraph (Fin 5)).not_isDiag_of_mem_edgeSet (e c).2
  have hH_adj : ∀ u v (_huv : u ≠ v), H.Adj u v ↔ s(u, v) ∈ Set.range (Subtype.val ∘ e) :=
    fun u v _ ↦ by rw [← SimpleGraph.mem_edgeSet, hH_edge]
  have hH_card : H.edgeFinset.card = 6 := by
    let g : Fin 6 → H.edgeSet := fun c ↦ ⟨(e c).1, hH_edge ▸ ⟨c, rfl⟩⟩
    have hinj : Function.Injective g := fun _ _ h ↦
      he_inj (congrArg (fun x : H.edgeSet ↦ x.1) h)
    have hsurj : Function.Surjective g := fun ⟨ed, hed⟩ ↦ by
      rw [hH_edge] at hed; obtain ⟨c, hc⟩ := hed; exact ⟨c, Subtype.ext hc⟩
    rw [SimpleGraph.edgeFinset_card]
    exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_fin 6)
  have hmk_ne : ∀ {p q a b : Fin 5},
      ((p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b)) → s(p, q) ≠ s(a, b) := fun h heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have h5inj : ∀ {v₀ v₁ v₂ v₃ v₄ : Fin 5}, v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₀ ≠ v₄ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₁ ≠ v₄ → v₂ ≠ v₃ → v₂ ≠ v₄ → v₃ ≠ v₄ →
      Function.Injective ![v₀, v₁, v₂, v₃, v₄] := by
    intro v₀ v₁ v₂ v₃ v₄ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals
      first | rfl | exact absurd hij (Ne.symm (by assumption)) | exact absurd hij (by assumption)
  by_cases hiso : ∃ v : Fin 5, H.degree v = 0
  · obtain ⟨v, hv⟩ := hiso
    have hv_no : ∀ w : Fin 5, ¬ H.Adj v w := fun w hw ↦ by
      have hm := (H.mem_neighborFinset v w).mpr hw
      rw [Finset.card_eq_zero.mp hv] at hm; exact absurd hm (Finset.notMem_empty _)
    have hK4 : ∀ a b : Fin 5, a ≠ v → b ≠ v → a ≠ b → H.Adj a b := by
      have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 5)).edgeFinset.filter (v ∉ ·) := by
        intro ed hed; rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        induction ed using Sym2.inductionOn with | hf x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        exact ⟨H.ne_of_adj hed, fun hmem ↦ by
          rcases Sym2.mem_iff.mp hmem with rfl | rfl <;>
            [exact hv_no y hed; exact hv_no x hed.symm]⟩
      have hfilt : ((⊤ : SimpleGraph (Fin 5)).edgeFinset.filter (v ∉ ·)).card ≤ 6 := by
        let S : Finset (Fin 5) := Finset.univ.erase v
        have hS : S.card = 4 := by simp [S]
        have hmap : (⊤ : SimpleGraph (Fin 5)).edgeFinset.filter (v ∉ ·) ⊆
            ((⊤ : SimpleGraph S).edgeFinset).image (Sym2.map Subtype.val) := by
          intro ed hed; rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at hed
          induction ed using Sym2.inductionOn with | hf x y =>
          rw [SimpleGraph.mem_edgeSet] at hed
          have hx : x ∈ S := Finset.mem_erase.mpr
            ⟨fun h ↦ hed.2 (h ▸ Sym2.mem_mk_left _ _), Finset.mem_univ _⟩
          have hy : y ∈ S := Finset.mem_erase.mpr
            ⟨fun h ↦ hed.2 (h ▸ Sym2.mem_mk_right _ _), Finset.mem_univ _⟩
          exact Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩),
            SimpleGraph.mem_edgeFinset.mpr (fun h ↦ hed.1 (congrArg Subtype.val h)), rfl⟩
        have hle := (Finset.card_le_card hmap).trans Finset.card_image_le
        rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe, hS] at hle
        simpa [Nat.choose_two_right] using hle
      have hfull := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro a b ha hb hab
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hfull, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hab, fun hm ↦ by
        rcases Sym2.mem_iff.mp hm with rfl | rfl <;> [exact ha rfl; exact hb rfl]⟩
    obtain ⟨u, huv⟩ : ∃ u : Fin 5, u ≠ v := exists_ne v
    have hrest : ((Finset.univ.erase v).erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hrest
    have hmr : ∀ t ∈ ({x, y, z} : Finset (Fin 5)), t ≠ u ∧ t ≠ v := fun t ht ↦ by
      rw [← hxyz, Finset.mem_erase, Finset.mem_erase] at ht; exact ⟨ht.1, ht.2.1⟩
    obtain ⟨hxu, hxv⟩ := hmr x (by simp); obtain ⟨hyu, hyv⟩ := hmr y (by simp)
    obtain ⟨hzu, hzv⟩ := hmr z (by simp)
    let e₀ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(v, u), huv.symm⟩
    have try_path : ∀ a b c : Fin 5, a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ u → c ≠ v →
        a ≠ b → a ≠ c → b ≠ c →
        s(u, a) ≠ (e (C e₀)).1 → s(a, b) ≠ (e (C e₀)).1 → s(b, c) ≠ (e (C e₀)).1 →
        HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
      intro a b c hau hav hbu hbv hcu hcv hab hac hbc h1 h2 h3
      refine hasRainbowCopy_pathGraph_five_of_avoiding he hH_adj (e₀ := e₀)
        (h5inj huv.symm hav.symm hbv.symm hcv.symm hau.symm hbu.symm hcu.symm hab hac hbc)
        fun i ↦ by fin_cases i <;> [exact Or.inr rfl; exact Or.inl ⟨hK4 u a huv hav hau.symm, h1⟩;
          exact Or.inl ⟨hK4 a b hav hbv hab, h2⟩; exact Or.inl ⟨hK4 b c hbv hcv hbc, h3⟩]
    by_cases h1 : (e (C e₀)).1 = s(u, x)
    · exact try_path y x z hyu hyv hxu hxv hzu hzv hxy.symm hyz hxz
        (h1 ▸ hmk_ne (.inr ⟨hyu, hxy.symm⟩))
        (h1 ▸ hmk_ne (.inl ⟨hyu, hxy.symm⟩))
        (h1 ▸ hmk_ne (.inr ⟨hzu, hxz.symm⟩))
    · by_cases h2 : (e (C e₀)).1 = s(x, y)
      · exact try_path x z y hxu hxv hzu hzv hyu hyv hxz hxy hyz.symm
          (h2 ▸ hmk_ne (.inl ⟨hxu.symm, hyu.symm⟩))
          (h2 ▸ hmk_ne (.inr ⟨hxz.symm, hyz.symm⟩))
          (h2 ▸ hmk_ne (.inl ⟨hxz.symm, hyz.symm⟩))
      · by_cases h3 : (e (C e₀)).1 = s(y, z)
        · exact try_path z x y hzu hzv hxu hxv hyu hyv hxz.symm hyz.symm hxy
            (h3 ▸ hmk_ne (.inl ⟨hyu.symm, hzu.symm⟩))
            (h3 ▸ hmk_ne (.inr ⟨hxy, hxz⟩))
            (h3 ▸ hmk_ne (.inl ⟨hxy, hxz⟩))
        · exact try_path x y z hxu hxv hyu hyv hzu hzv hxy hxz hyz
            (Ne.symm h1) (Ne.symm h2) (Ne.symm h3)
  · push Not at hiso
    have hdeg_pos : ∀ v : Fin 5, 1 ≤ H.degree v := fun v ↦ Nat.pos_of_ne_zero (hiso v)
    by_cases huniv : ∃ v : Fin 5, H.degree v = 4
    · obtain ⟨v, hv⟩ := huniv
      have hv_all : ∀ w : Fin 5, w ≠ v → H.Adj v w := fun w hw ↦ by
        have hsub : H.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦ Finset.mem_erase.mpr
          ⟨(H.ne_of_adj ((H.mem_neighborFinset v u).mp hu)).symm, Finset.mem_univ _⟩
        have hfull := Finset.eq_of_subset_of_card_le hsub (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hv,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin])
        exact (H.mem_neighborFinset v w).mp (hfull ▸ Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
      have hrest_card : (H.edgeFinset.filter (v ∉ ·)).card = 2 := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := H.edgeFinset) (p := (v ∈ ·))
        have hdeg_eq : (H.edgeFinset.filter (v ∈ ·)).card = H.degree v := by
          convert card_edgeFinset_filter_mem_eq_degree H v
        rw [hdeg_eq, hv, hH_card] at hsum
        omega
      obtain ⟨ed₁, ed₂, hed_ne, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
      have hed₁ : ed₁ ∈ H.edgeFinset.filter (v ∉ ·) := hrest_eq ▸ by simp
      have hed₂ : ed₂ ∈ H.edgeFinset.filter (v ∉ ·) := hrest_eq ▸ by simp
      induction ed₁ using Sym2.inductionOn with | hf x₁ y₁ =>
      induction ed₂ using Sym2.inductionOn with | hf x₂ y₂ =>
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed₁ hed₂
      have hx₁v : x₁ ≠ v := fun h ↦ hed₁.2 (h ▸ Sym2.mem_mk_left _ _)
      have hy₁v : y₁ ≠ v := fun h ↦ hed₁.2 (h ▸ Sym2.mem_mk_right _ _)
      have hx₂v : x₂ ≠ v := fun h ↦ hed₂.2 (h ▸ Sym2.mem_mk_left _ _)
      have hy₂v : y₂ ≠ v := fun h ↦ hed₂.2 (h ▸ Sym2.mem_mk_right _ _)
      have hshared : ∀ a b c : Fin 5, a ≠ v → b ≠ v → c ≠ v → b ≠ c →
          H.Adj a b → H.Adj a c → HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
        intro a b c hav hbv hcv hbc hab hac
        have hrem : (Finset.univ \ {v, a, b, c}).Nonempty := by
          rw [Finset.sdiff_nonempty]; intro hsub
          have h1 := Finset.card_le_card hsub
          have h2 : ({v, a, b, c} : Finset (Fin 5)).card ≤ 4 := (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
              (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
          rw [Finset.card_univ, Fintype.card_fin] at h1; omega
        obtain ⟨d, hd⟩ := hrem
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at hd
        rcases hd with ⟨hdv, hda, hdb, hdc⟩
        exact hasRainbowCopy_pathGraph_five_of_H he hH_adj
          (h5inj (v₀ := d) (v₁ := v) (v₂ := b) (v₃ := a) (v₄ := c)
            hdv hdb hda hdc hbv.symm hav.symm hcv.symm
            (H.ne_of_adj hab).symm hbc (H.ne_of_adj hac))
          fun i ↦ by fin_cases i <;> [exact (hv_all d hdv).symm; exact hv_all b hbv;
            exact hab.symm; exact hac]
      by_cases h1 : x₁ = x₂
      · subst h1
        exact hshared x₁ y₁ y₂ hx₁v hy₁v hy₂v (fun h ↦ hed_ne (by rw [h])) hed₁.1 hed₂.1
      · by_cases h2 : x₁ = y₂
        · subst h2
          exact hshared x₁ y₁ x₂ hx₁v hy₁v hx₂v
            (fun h ↦ hed_ne (by rw [h, Sym2.eq_swap])) hed₁.1 hed₂.1.symm
        · by_cases h3 : y₁ = x₂
          · subst h3
            exact hshared y₁ x₁ y₂ hy₁v hx₁v hy₂v
              (fun h ↦ hed_ne (by rw [h, Sym2.eq_swap])) hed₁.1.symm hed₂.1
          · by_cases h4 : y₁ = y₂
            · subst h4
              exact hshared y₁ x₁ x₂ hy₁v hx₁v hx₂v (fun h ↦ hed_ne (by rw [h]))
                hed₁.1.symm hed₂.1.symm
            · have hab := H.ne_of_adj hed₁.1; have hcd := H.ne_of_adj hed₂.1
              let e₀ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(y₁, x₂), h3⟩
              by_cases hc1 : (e (C e₀)).1 = s(x₁, y₁)
              · exact hasRainbowCopy_pathGraph_five_of_avoiding he hH_adj (e₀ := e₀)
                  (h5inj (v₀ := x₁) (v₁ := v) (v₂ := y₂) (v₃ := x₂) (v₄ := y₁)
                    hx₁v h2 h1 hab hy₂v.symm hx₂v.symm hy₁v.symm
                    hcd.symm (Ne.symm h4) (Ne.symm h3))
                  fun i ↦ by fin_cases i <;> [
                    exact Or.inl ⟨(hv_all x₁ hx₁v).symm,
                      hc1 ▸ hmk_ne (.inr ⟨hx₁v.symm, hy₁v.symm⟩)⟩;
                    exact Or.inl ⟨hv_all y₂ hy₂v, hc1 ▸ hmk_ne (.inl ⟨hx₁v.symm, hy₁v.symm⟩)⟩;
                    exact Or.inl ⟨hed₂.1.symm, hc1 ▸ hmk_ne (.inl ⟨Ne.symm h2, Ne.symm h4⟩)⟩;
                    exact Or.inr Sym2.eq_swap]
              · by_cases hc2 : (e (C e₀)).1 = s(x₂, y₂)
                · exact hasRainbowCopy_pathGraph_five_of_avoiding he hH_adj (e₀ := e₀)
                    (h5inj (v₀ := y₂) (v₁ := v) (v₂ := x₁) (v₃ := y₁) (v₄ := x₂)
                      hy₂v (Ne.symm h2) (Ne.symm h4) hcd.symm hx₁v.symm hy₁v.symm hx₂v.symm
                      hab h1 h3)
                    fun i ↦ by fin_cases i <;> [
                      exact Or.inl ⟨(hv_all y₂ hy₂v).symm,
                        hc2 ▸ hmk_ne (.inr ⟨hx₂v.symm, hy₂v.symm⟩)⟩;
                      exact Or.inl ⟨hv_all x₁ hx₁v, hc2 ▸ hmk_ne (.inl ⟨hx₂v.symm, hy₂v.symm⟩)⟩;
                      exact Or.inl ⟨hed₁.1, hc2 ▸ hmk_ne (.inl ⟨h1, h2⟩)⟩;
                      exact Or.inr rfl]
                · by_cases hc3 : (e (C e₀)).1 = s(y₂, v)
                  · exact hasRainbowCopy_pathGraph_five_of_avoiding he hH_adj (e₀ := e₀)
                      (h5inj (v₀ := v) (v₁ := x₁) (v₂ := y₁) (v₃ := x₂) (v₄ := y₂)
                        hx₁v.symm hy₁v.symm hx₂v.symm hy₂v.symm hab h1 h2 h3 h4 hcd)
                      fun i ↦ by fin_cases i <;> [
                        exact Or.inl ⟨hv_all x₁ hx₁v, hc3 ▸ hmk_ne (.inr ⟨h2, hx₁v⟩)⟩;
                        exact Or.inl ⟨hed₁.1, hc3 ▸ hmk_ne (.inl ⟨h2, hx₁v⟩)⟩;
                        exact Or.inr rfl;
                        exact Or.inl ⟨hed₂.1, hc3 ▸ hmk_ne (.inl ⟨hcd, hx₂v⟩)⟩]
                  · exact hasRainbowCopy_pathGraph_five_of_avoiding he hH_adj (e₀ := e₀)
                      (h5inj (v₀ := x₁) (v₁ := y₁) (v₂ := x₂) (v₃ := y₂) (v₄ := v)
                        hab h1 h2 hx₁v h3 h4 hy₁v hcd hx₂v hy₂v)
                      fun i ↦ by fin_cases i <;> [
                        exact Or.inl ⟨hed₁.1, Ne.symm hc1⟩;
                        exact Or.inr rfl;
                        exact Or.inl ⟨hed₂.1, Ne.symm hc2⟩;
                        exact Or.inl ⟨(hv_all y₂ hy₂v).symm, Ne.symm hc3⟩]
    · push Not at huniv
      by_contra hno_rain
      have hdeg3 : ∃ v : Fin 5, H.degree v = 3 := by
        by_contra! hne3
        have hle2 : ∀ w : Fin 5, H.degree w ≤ 2 := fun w ↦ by
          have hlt5 : H.degree w ≤ 4 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            simpa using Finset.card_le_card (fun u hu ↦ Finset.mem_erase.mpr
              ⟨(H.ne_of_adj ((H.mem_neighborFinset w u).mp hu)).symm, Finset.mem_univ _⟩ :
              H.neighborFinset w ⊆ Finset.univ.erase w)
          have hw4 := huniv w
          have hw3 := hne3 w
          omega
        have hle10 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hle2 w
        have htwice : ∑ w : Fin 5, H.degree w = 2 * 6 :=
          (H.sum_degrees_eq_twice_card_edges).trans (by congr 1; convert hH_card)
        rw [htwice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle10
        omega
      obtain ⟨v, hv⟩ := hdeg3
      have hdiff_card : (Finset.univ \ insert v (H.neighborFinset v)).card = 1 := by
        have hins : (insert v (H.neighborFinset v)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp),
            SimpleGraph.card_neighborFinset_eq_degree, hv]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hins]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hd_mem : d ∈ Finset.univ \ insert v (H.neighborFinset v) :=
        hd_eq ▸ Finset.mem_singleton_self d
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        H.mem_neighborFinset, true_and, not_or] at hd_mem
      obtain ⟨hdv, hd_nadj⟩ := hd_mem
      obtain ⟨a, ha⟩ : (H.neighborFinset d).Nonempty := Finset.card_pos.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_pos d)
      have had := (H.mem_neighborFinset d a).mp ha
      have had_ne : a ≠ d := (H.ne_of_adj had).symm
      have hav_ne : a ≠ v := fun h ↦ hd_nadj (h ▸ had.symm)
      have ha_nv : a ∈ H.neighborFinset v := by
        have hnin : a ∉ Finset.univ \ insert v (H.neighborFinset v) := by
          rw [hd_eq, Finset.mem_singleton]; exact had_ne
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_not] at hnin
        exact hnin.resolve_left hav_ne
      have herase : ((H.neighborFinset v).erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha_nv, SimpleGraph.card_neighborFinset_eq_degree, hv]
      obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp herase
      have hb_er : b ∈ (H.neighborFinset v).erase a := hbc_eq ▸ Finset.mem_insert_self b {c}
      have hc_er : c ∈ (H.neighborFinset v).erase a :=
        hbc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      have hbv := (H.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hb_er)
      have hcv := (H.mem_neighborFinset v c).mp (Finset.mem_of_mem_erase hc_er)
      have hav := (H.mem_neighborFinset v a).mp ha_nv
      have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hca : c ≠ a := (Finset.mem_erase.mp hc_er).1
      have hbd : b ≠ d := fun h ↦ hd_nadj (h ▸ hbv)
      have hcd : c ≠ d := fun h ↦ hd_nadj (h ▸ hcv)
      have hbv_ne : b ≠ v := (H.ne_of_adj hbv).symm
      have hcv_ne : c ≠ v := (H.ne_of_adj hcv).symm
      have hndb : ¬ H.Adj d b := fun hdb ↦ hno_rain (hasRainbowCopy_pathGraph_five_of_H he hH_adj
        (h5inj (v₀ := c) (v₁ := v) (v₂ := a) (v₃ := d) (v₄ := b)
          hcv_ne hca hcd hbc.symm hav_ne.symm (Ne.symm hdv) hbv_ne.symm
          had_ne hba.symm hbd.symm)
        fun i ↦ by fin_cases i <;> [exact hcv.symm; exact hav; exact had.symm; exact hdb])
      have hndc : ¬ H.Adj d c := fun hdc ↦ hno_rain (hasRainbowCopy_pathGraph_five_of_H he hH_adj
        (h5inj (v₀ := b) (v₁ := v) (v₂ := a) (v₃ := d) (v₄ := c)
          hbv_ne hba hbd hbc hav_ne.symm (Ne.symm hdv) hcv_ne.symm
          had_ne hca.symm hcd.symm)
        fun i ↦ by fin_cases i <;> [exact hbv.symm; exact hav; exact had.symm; exact hdc])
      have hnbc : ¬ H.Adj b c := fun hadjbc ↦ hno_rain (hasRainbowCopy_pathGraph_five_of_H he hH_adj
        (h5inj (v₀ := d) (v₁ := a) (v₂ := v) (v₃ := b) (v₄ := c)
          had_ne.symm hdv hbd.symm hcd.symm hav_ne hba.symm hca.symm
          hbv_ne.symm hcv_ne.symm hbc)
        fun i ↦ by fin_cases i <;> [exact had; exact hav.symm; exact hbv; exact hadjbc])
      have hnab : ¬ H.Adj a b := fun hab ↦ hno_rain (hasRainbowCopy_pathGraph_five_of_H he hH_adj
        (h5inj (v₀ := d) (v₁ := a) (v₂ := b) (v₃ := v) (v₄ := c)
          had_ne.symm hbd.symm hdv hcd.symm hba.symm hav_ne hca.symm
          hbv_ne hbc hcv_ne.symm)
        fun i ↦ by fin_cases i <;> [exact had; exact hab; exact hbv.symm; exact hcv])
      have hnac : ¬ H.Adj a c := fun hac ↦ hno_rain (hasRainbowCopy_pathGraph_five_of_H he hH_adj
        (h5inj (v₀ := d) (v₁ := a) (v₂ := c) (v₃ := v) (v₄ := b)
          had_ne.symm hcd.symm hdv hbd.symm hca.symm hav_ne hba.symm
          hcv_ne hbc.symm hbv_ne.symm)
        fun i ↦ by fin_cases i <;> [exact had; exact hac; exact hcv.symm; exact hbv])
      have hcov5 : ∀ z : Fin 5, z = v ∨ z = d ∨ z = a ∨ z = b ∨ z = c := fun z ↦ by
        by_cases hzv : H.Adj v z
        · by_cases hza : z = a
          · exact Or.inr (Or.inr (Or.inl hza))
          · have hz_er : z ∈ (H.neighborFinset v).erase a :=
              Finset.mem_erase.mpr ⟨hza, (H.mem_neighborFinset v z).mpr hzv⟩
            rw [hbc_eq] at hz_er; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_er
            exact Or.inr (Or.inr (Or.inr hz_er))
        · by_cases hvz : z = v
          · exact Or.inl hvz
          · have hz_in : z ∈ Finset.univ \ insert v (H.neighborFinset v) := by simp [hvz, hzv]
            rw [hd_eq, Finset.mem_singleton] at hz_in; exact Or.inr (Or.inl hz_in)
      let S : Finset (Sym2 (Fin 5)) := {s(v, a), s(v, b), s(v, c), s(d, a)}
      have hsub_S : H.edgeFinset ⊆ S := by
        intro ed hed
        induction ed using Sym2.inductionOn with | hf x y =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hed
        rcases hcov5 x with rfl | rfl | rfl | rfl | rfl <;>
          rcases hcov5 y with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact (H.ne_of_adj hed rfl).elim
          | exact absurd hed hd_nadj | exact absurd hed.symm hd_nadj
          | exact absurd hed hndb | exact absurd hed.symm hndb
          | exact absurd hed hndc | exact absurd hed.symm hndc
          | exact absurd hed hnbc | exact absurd hed.symm hnbc
          | exact absurd hed hnab | exact absurd hed.symm hnab
          | exact absurd hed hnac | exact absurd hed.symm hnac
          | simp [S, Sym2.eq_swap]
      have hle4 : S.card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      have hcard_le := (Finset.card_le_card hsub_S).trans hle4
      omega

/-- Any coloring of `K_5` using at least `6` distinct colors contains a rainbow copy of `P_5`. -/
theorem hasRainbowCopy_pathGraph_five_of_six_le_fin_five {K : Type*}
    (C : SimpleGraph.TopEdgeLabeling (Fin 5) K) (S : Finset K) (hS : 6 ≤ S.card)
    (hused : (S : Set K) ⊆ Set.range C) :
    HasRainbowCopy (SimpleGraph.pathGraph 5) C := by
  classical
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  let eT : Fin 6 ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let U : Set K := (Subtype.val ∘ eT) '' {i : Fin 6 | i ≠ 5}
  let f : K → Fin 6 := fun c ↦
    if hc : c ∈ U then
      eT.symm ⟨c, by
        obtain ⟨i, _, hi⟩ := hc
        change (eT i).1 = c at hi
        rw [← hi]
        exact (eT i).2⟩
    else 5
  have hsurj : IsExactEdgeLabeling (C.compRight f) := by
    rw [isExactEdgeLabeling_iff]
    intro i
    obtain ⟨ed, hed⟩ := hused (hTS (eT i).2)
    refine ⟨ed, ?_⟩
    change f (C ed) = i
    rw [hed]
    by_cases hi5 : i = 5
    · subst hi5
      have hnot : (eT 5).1 ∉ U := by
        rintro ⟨j, hj, heq⟩
        exact hj (eT.injective (Subtype.ext heq))
      simp only [f, hnot, ↓reduceDIte]
    · have hmem : (eT i).1 ∈ U := ⟨i, hi5, rfl⟩
      simp only [f, hmem, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact HasRainbowCopy.compRight
    (hasRainbowCopy_pathGraph_five_of_isExactEdgeLabeling_six_fin_five (C.compRight f) hsurj)

end Theorem21

end Papers.arxiv_2601_13944
