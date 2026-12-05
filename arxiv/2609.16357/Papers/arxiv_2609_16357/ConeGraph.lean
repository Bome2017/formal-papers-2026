module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abel Cabrera-Martínez, José Luis
López-Carmona, Ismael Rios-Villamar, and Alejandro Serrano-Díaz, "Independent domination in
central graphs", arXiv:2609.16357 (v1), https://arxiv.org/abs/2609.16357v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_16357.CliqueFormula

import Papers.arxiv_2609_16357.TriangleFree

/-!
# Independent Domination in Central Graphs of Cones, Complete Graphs, and Wheels

Exact cone recurrence and closed evaluations for the independent domination number of central
graphs, formalizing the join-with-$K_1$ analysis of Abel Cabrera-Martínez, José Luis López-Carmona,
Ismael Rios-Villamar, and Alejandro Serrano-Díaz, *Independent domination in central graphs*
(`arXiv:2609.16357v1`).

Given a finite connected graph $G$ of order $n \ge 3$, its cone $K_1 + G$ is modeled by
`SimpleGraph.coneGraph G` on `Option V` with apex `none`. This module establishes:
* **Apex-clique attainment on $K_1 + G$**: there exists a nonempty clique $S$ of `coneGraph G`
  containing the apex `none` (equivalently, $S \not\subseteq \mathrm{range}(\mathrm{some})$) that
  attains the clique minimization formula
  $i(\mathtt{C}(K_1 + G)) = |S| + |E((K_1 + G) - S)| + \delta(P_{K_1 + G}(S))$;
* **Cone recurrence**: $i(\mathtt{C}(K_1 + G)) = i(\mathtt{C}(G)) + 1$;
* **Complete graphs**: for every complete graph $K_n$ of order $n \ge 3$ (both on `Fin n` and on
  any `[Fintype V]`), $i(\mathtt{C}(K_n)) = n - 1$;
* **Wheel graphs**: `wheelGraph m ≃g coneGraph (cycleGraph m)` for all $m$, yielding
  `(wheelGraph m).centralGraph.indepDominationNumber = m` for $m \ge 3$ and, for wheels $W_n$ of
  order $n \ge 4$ (`wheelGraph (n - 1)` on `Option (Fin (n - 1))`),
  $i(\mathtt{C}(K_n)) = i(\mathtt{C}(W_n)) = n - 1$.

## Main declarations

* `SimpleGraph.exists_isClique_coneGraph_mem_none_indepDominationNumber_centralGraph`: attainment
  of $i(\mathtt{C}(K_1 + G))$ on a nonempty clique $S$ of `coneGraph G` with `none ∈ S`.
* `SimpleGraph.exists_isClique_coneGraph_not_subset_some_indepDominationNumber_centralGraph`:
  attainment of $i(\mathtt{C}(K_1 + G))$ on a nonempty clique $S$ of `coneGraph G` with
  $S \not\subseteq \mathrm{range}(\mathrm{some})$.
* `SimpleGraph.indepDominationNumber_centralGraph_coneGraph`:
  `(coneGraph G).centralGraph.indepDominationNumber = G.centralGraph.indepDominationNumber + 1`
  for connected `G` with `3 ≤ Fintype.card V`.
* `SimpleGraph.indepDominationNumber_centralGraph_top_fin`:
  `(⊤ : SimpleGraph (Fin n)).centralGraph.indepDominationNumber = n - 1` for `3 ≤ n`.
* `SimpleGraph.indepDominationNumber_centralGraph_top`:
  `(⊤ : SimpleGraph V).centralGraph.indepDominationNumber = Fintype.card V - 1` for
  `3 ≤ Fintype.card V`.
* `SimpleGraph.wheelGraphIsoConeGraphCycleGraph`: canonical graph isomorphism
  `wheelGraph m ≃g coneGraph (cycleGraph m)`.
* `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph_eq_cycleGraph_add_one`:
  `(wheelGraph m).centralGraph.indepDominationNumber =
  (cycleGraph m).centralGraph.indepDominationNumber + 1` for `3 ≤ m`.
* `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph`:
  `(wheelGraph m).centralGraph.indepDominationNumber = m` for `3 ≤ m`.
* `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph_order`:
  `(wheelGraph (n - 1)).centralGraph.indepDominationNumber = n - 1` for `4 ≤ n`.
* `SimpleGraph.indepDominationNumber_centralGraph_top_and_wheelGraph`:
  `(⊤ : SimpleGraph (Fin n)).centralGraph.indepDominationNumber =
  (wheelGraph (n - 1)).centralGraph.indepDominationNumber ∧
  (wheelGraph (n - 1)).centralGraph.indepDominationNumber = n - 1` for `4 ≤ n`.

## Source correspondence

Anchored to `IndDomCentral_Article_.tex`:
* `\label{lem:K1G}`, `\label{lem-k11}`, `\label{lem-k12}`:
  `SimpleGraph.exists_isClique_coneGraph_mem_none_indepDominationNumber_centralGraph`,
  `SimpleGraph.exists_isClique_coneGraph_not_subset_some_indepDominationNumber_centralGraph`.
* `\label{theo:iCK1+G}`: `SimpleGraph.indepDominationNumber_centralGraph_coneGraph`.
* Proposition following `\label{theo:iCK1+G}` (complete-graph evaluation and wheel-to-cycle cone
  reduction): `SimpleGraph.indepDominationNumber_centralGraph_top_fin`,
  `SimpleGraph.indepDominationNumber_centralGraph_top`,
  `SimpleGraph.wheelGraphIsoConeGraphCycleGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph_eq_cycleGraph_add_one`,
  `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph`,
  `SimpleGraph.indepDominationNumber_centralGraph_wheelGraph_order`,
  `SimpleGraph.indepDominationNumber_centralGraph_top_and_wheelGraph`.

-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_16357

/-! ### 1. Structural Helpers for Vertex Deletion on Cone Graphs -/

section ConeHelpers

variable {V W : Type*}

private lemma Iso.ncard_edgeSet_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e.mapEdgeSet

private lemma isClique_coneGraph_insert_none {G : SimpleGraph V} {X : Set V}
    (hX : G.IsClique X) :
    (coneGraph G).IsClique (insert none (Option.some '' X)) := by
  rintro x (rfl | ⟨u, hu, rfl⟩) y (rfl | ⟨v, hv, rfl⟩) hne
  · exact absurd rfl hne
  · exact coneGraph_adj_none_some G v
  · exact coneGraph_adj_some_none G u
  · exact (coneGraph_adj_some_some G u v).mpr (hX hu hv fun h ↦ hne (congrArg Option.some h))

private lemma isClique_preimage_some_of_isClique_coneGraph {G : SimpleGraph V}
    {Y : Set (Option V)} (hY : (coneGraph G).IsClique Y) :
    G.IsClique (Option.some ⁻¹' Y) := by
  intro u hu v hv huv
  exact (coneGraph_adj_some_some G u v).mp (hY hu hv ((Option.some_injective V).ne huv))

private def induceComplConeGraphInsertNoneIso (G : SimpleGraph V) (X : Set V) :
    (coneGraph G).induce (insert none (Option.some '' X))ᶜ ≃g G.induce Xᶜ where
  toFun
    | ⟨none, hz⟩ => False.elim (hz (Set.mem_insert none _))
    | ⟨some v, hz⟩ => ⟨v, fun hvX ↦ hz (Set.mem_insert_of_mem none ⟨v, hvX, rfl⟩)⟩
  invFun v := ⟨some v.1, by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, reduceCtorEq, Set.mem_image,
      Option.some.injEq, exists_eq_right, false_or]
    exact v.2⟩
  left_inv := fun ⟨z, hz⟩ ↦ by
    cases z with
    | none => exact False.elim (hz (Set.mem_insert none _))
    | some v => rfl
  right_inv := fun ⟨v, _⟩ ↦ rfl
  map_rel_iff' {z₁ z₂} := by
    rcases z₁ with ⟨u, hu⟩
    rcases z₂ with ⟨v, hv⟩
    cases u with
    | none => exact False.elim (hu (Set.mem_insert none _))
    | some a =>
      cases v with
      | none => exact False.elim (hv (Set.mem_insert none _))
      | some b => exact coneGraph_adj_some_some G a b

private lemma ncard_edgeSet_induce_compl_coneGraph_insert_none (G : SimpleGraph V) (X : Set V) :
    ((coneGraph G).induce (insert none (Option.some '' X))ᶜ).edgeSet.ncard =
      (G.induce Xᶜ).edgeSet.ncard :=
  Iso.ncard_edgeSet_eq (induceComplConeGraphInsertNoneIso G X)

private def induceComplConeGraphImageSomeIso (G : SimpleGraph V) (X : Set V) :
    (coneGraph G).induce (Option.some '' X)ᶜ ≃g coneGraph (G.induce Xᶜ) where
  toFun
    | ⟨none, _⟩ => none
    | ⟨some v, hz⟩ => some ⟨v, fun hvX ↦ hz ⟨v, hvX, rfl⟩⟩
  invFun
    | none => ⟨none, by simp⟩
    | some v => ⟨some v.1, fun ⟨w, hwX, hw⟩ ↦ v.2 (Option.some.inj hw ▸ hwX)⟩
  left_inv := fun ⟨z, _⟩ ↦ by cases z <;> rfl
  right_inv := fun z ↦ by cases z <;> rfl
  map_rel_iff' {z₁ z₂} := by
    rcases z₁ with ⟨none | a, ha⟩ <;> rcases z₂ with ⟨none | b, hb⟩
    · simp
    · simp
    · simp
    · exact coneGraph_adj_some_some G a b

private lemma ncard_edgeSet_induce_compl_coneGraph_image_some [Fintype V] (G : SimpleGraph V)
    (S₀ : Finset V) :
    ((coneGraph G).induce (Option.some '' (S₀ : Set V))ᶜ).edgeSet.ncard =
      (G.induce (S₀ : Set V)ᶜ).edgeSet.ncard + (Fintype.card V - S₀.card) := by
  classical
  rw [Iso.ncard_edgeSet_eq (induceComplConeGraphImageSomeIso G (S₀ : Set V)),
    ncard_edgeSet_coneGraph (G.induce (S₀ : Set V)ᶜ)]
  have hcard : Fintype.card ((S₀ : Set V)ᶜ : Set V) = Fintype.card V - S₀.card := by
    rw [Fintype.card_of_subtype S₀ᶜ (by intro x; simp), card_compl]
  rw [hcard]

private lemma ncard_edgeSet_induce_eq_one_of_pair_adj {G : SimpleGraph V} {U : Set V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (hadj : G.Adj u v) (hU : ∀ x ∈ U, x = u ∨ x = v) :
    (G.induce U).edgeSet.ncard = 1 := by
  let a₀ : U := ⟨u, hu⟩
  let b₀ : U := ⟨v, hv⟩
  have heq_set : (G.induce U).edgeSet = {s(a₀, b₀)} := by
    ext e
    simp only [Set.mem_singleton_iff]
    induction e using Sym2.ind with | _ x y =>
      have hx_or : x = a₀ ∨ x = b₀ :=
        (hU x.1 x.2).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
      have hy_or : y = a₀ ∨ y = b₀ :=
        (hU y.1 y.2).imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)
      constructor
      · intro hxy
        have hne : x ≠ y := (G.induce U).ne_of_adj hxy
        rcases hx_or with rfl | rfl <;> rcases hy_or with rfl | rfl
        · exact absurd rfl hne
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne
      · intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
  rw [heq_set, Set.ncard_singleton]

end ConeHelpers

/-! ### 2. Apex-Clique Attainment and Cone Recurrence -/

section ConeRecurrence

variable {V : Type*}

/-- For every finite connected graph `G` of order at least `3`, there exists a nonempty clique `S`
of `coneGraph G` containing the cone apex `none` such that
`(coneGraph G).centralGraph.indepDominationNumber =
S.card + |E((coneGraph G) - S)| + δ(P_{coneGraph G}(S))`. -/
theorem exists_isClique_coneGraph_mem_none_indepDominationNumber_centralGraph [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∃ S : Finset (Option V), S.Nonempty ∧ (coneGraph G).IsClique (S : Set (Option V)) ∧
      none ∈ S ∧
      (centralGraph (coneGraph G)).indepDominationNumber =
        S.card + ((coneGraph G).induce (S : Set (Option V))ᶜ).edgeSet.ncard +
          privateNeighborIndicator (coneGraph G) (S : Set (Option V)) := by
  classical
  have hn_cone : 3 ≤ Fintype.card (Option V) := by
    rw [Fintype.card_option]
    omega
  obtain ⟨D', hD'_ne, hD'_cl, hD'_priv, hD'_eq⟩ :=
    exists_nonempty_isClique_indepDominationNumber_centralGraph (coneGraph G)
      (connected_coneGraph G) hn_cone
  by_cases hnone : none ∈ D'
  · exact ⟨D', hD'_ne, hD'_cl, hnone, by rw [hD'_priv, Nat.add_zero, hD'_eq]⟩
  · let someEmb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
    let S₀ : Finset V := D'.preimage Option.some (Option.some_injective V).injOn
    have hmap : S₀.map someEmb = D' := by
      ext z
      rcases z with _ | v
      · simp [someEmb, hnone]
      · simp [someEmb, S₀]
    have hcoe_D' : (D' : Set (Option V)) = Option.some '' (S₀ : Set V) := by
      rw [← hmap, coe_map]
      rfl
    have hcard_D' : D'.card = S₀.card := by
      rw [← hmap, card_map]
    have hS₀_cl : G.IsClique (S₀ : Set V) := by
      have hpre : (S₀ : Set V) = Option.some ⁻¹' (D' : Set (Option V)) := by
        ext v
        simp [S₀]
      rw [hpre]
      exact isClique_preimage_some_of_isClique_coneGraph hD'_cl
    have hS₀_ne_univ : S₀ ≠ Finset.univ := by
      intro huniv
      have hmem_priv : none ∈ privateNeighborSet (coneGraph G) (D' : Set (Option V)) := by
        rw [mem_privateNeighborSet]
        refine ⟨hnone, ?_⟩
        ext z
        rcases z with _ | v
        · simp [hcoe_D']
        · simp [hcoe_D', huniv]
      have hempty := privateNeighborIndicator_eq_zero_iff.mp hD'_priv
      rw [hempty] at hmem_priv
      exact hmem_priv
    have hS₀_lt : S₀.card < Fintype.card V := by
      simpa using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S₀, hS₀_ne_univ⟩)
    have hD'_edges : ((coneGraph G).induce (D' : Set (Option V))ᶜ).edgeSet.ncard =
        (G.induce (S₀ : Set V)ᶜ).edgeSet.ncard + (Fintype.card V - S₀.card) := by
      rw [hcoe_D', ncard_edgeSet_induce_compl_coneGraph_image_some]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hS₀_lt) with hcard_eq | hcard_lt
    · -- Case `|S₀| = n - 1`: swap a neighbor `v_k ∈ S₀` of the unique vertex `v₁ ∉ S₀` for `none`
      have hsdiff_card : #(Finset.univ \ S₀) = 1 := by
        rw [card_sdiff_of_subset (subset_univ S₀), card_univ]
        omega
      obtain ⟨v₁, hv₁_eq⟩ := card_eq_one.mp hsdiff_card
      have hv₁_iff : ∀ x : V, x ∉ S₀ ↔ x = v₁ := fun x ↦ by
        simpa [Finset.ext_iff] using Finset.ext_iff.mp hv₁_eq x
      have hv₁_notMem : v₁ ∉ S₀ := (hv₁_iff v₁).mpr rfl
      have hG_compl_edges : (G.induce (S₀ : Set V)ᶜ).edgeSet.ncard = 0 := by
        rw [Set.ncard_eq_zero]
        ext e
        simp only [Set.mem_empty_iff_false, iff_false]
        induction e using Sym2.ind with | _ a b =>
          intro hab
          have ha : a.1 = v₁ := (hv₁_iff a.1).mp a.2
          have hb : b.1 = v₁ := (hv₁_iff b.1).mp b.2
          exact (G.induce (S₀ : Set V)ᶜ).ne_of_adj hab (Subtype.ext (ha.trans hb.symm))
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨vk, hadj_vk⟩ :=
        exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated v₁)
      have hvk_mem : vk ∈ S₀ := by
        by_contra hvk_not
        exact G.ne_of_adj hadj_vk ((hv₁_iff vk).mp hvk_not).symm
      let T : Finset V := S₀.erase vk
      let S' : Finset (Option V) := insert none (T.map someEmb)
      have hT_cl : G.IsClique (T : Set V) :=
        fun _ hu _ hv huv ↦ hS₀_cl (erase_subset vk S₀ hu) (erase_subset vk S₀ hv) huv
      have hS'_coe : (S' : Set (Option V)) = insert none (Option.some '' (T : Set V)) := by
        simp [S', someEmb]
      have hS'_cl : (coneGraph G).IsClique (S' : Set (Option V)) := by
        rw [hS'_coe]
        exact isClique_coneGraph_insert_none hT_cl
      have hS'_card : S'.card = S₀.card := by
        have hnone_not : none ∉ T.map someEmb := by simp [someEmb]
        rw [card_insert_of_notMem hnone_not, card_map, card_erase_of_mem hvk_mem]
        omega
      have hS'_priv : privateNeighborIndicator (coneGraph G) (S' : Set (Option V)) = 0 := by
        rw [hS'_coe, privateNeighborIndicator_coneGraph_insert_none,
          privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
        rintro w ⟨hwT, hwN⟩
        have hw_or : w = vk ∨ w = v₁ := by
          by_cases hwk : w = vk
          · exact Or.inl hwk
          · exact Or.inr ((hv₁_iff w).mp fun hwS₀ ↦ hwT (mem_erase.mpr ⟨hwk, hwS₀⟩))
        rcases hw_or with hwk | hw1
        · rw [hwk] at hwN
          have hv₁_mem : v₁ ∈ (T : Set V) := hwN ▸ hadj_vk.symm
          exact hv₁_notMem (erase_subset vk S₀ hv₁_mem)
        · rw [hw1] at hwN
          have hvk_in_T : vk ∈ (T : Set V) := hwN ▸ hadj_vk
          exact notMem_erase vk S₀ hvk_in_T
      have hT_compl_edges : (G.induce (T : Set V)ᶜ).edgeSet.ncard = 1 :=
        ncard_edgeSet_induce_eq_one_of_pair_adj
          (fun h ↦ hv₁_notMem (erase_subset vk S₀ h))
          (notMem_erase vk S₀)
          hadj_vk
          fun x hx ↦ by
            by_cases hxk : x = vk
            · exact Or.inr hxk
            · exact Or.inl ((hv₁_iff x).mp fun hxS₀ ↦ hx (mem_erase.mpr ⟨hxk, hxS₀⟩))
      have hS'_edges : ((coneGraph G).induce (S' : Set (Option V))ᶜ).edgeSet.ncard = 1 := by
        rw [hS'_coe, ncard_edgeSet_induce_compl_coneGraph_insert_none, hT_compl_edges]
      refine ⟨S', insert_nonempty _ _, hS'_cl, mem_insert_self _ _, ?_⟩
      rw [hD'_eq, hcard_D', hD'_edges, hG_compl_edges, hS'_card, hS'_edges, hS'_priv]
      omega
    · -- Case `|S₀| ≤ n - 2`: adjoining `none` directly to `S₀` attains the minimum
      let S' : Finset (Option V) := insert none (S₀.map someEmb)
      have hS'_coe : (S' : Set (Option V)) = insert none (Option.some '' (S₀ : Set V)) := by
        simp [S', someEmb]
      have hS'_ne : S'.Nonempty := insert_nonempty _ _
      have hS'_cl : (coneGraph G).IsClique (S' : Set (Option V)) := by
        rw [hS'_coe]
        exact isClique_coneGraph_insert_none hS₀_cl
      have hS'_card : S'.card = S₀.card + 1 := by
        have hnone_not : none ∉ S₀.map someEmb := by simp [someEmb]
        rw [card_insert_of_notMem hnone_not, card_map]
      have hS'_edges : ((coneGraph G).induce (S' : Set (Option V))ᶜ).edgeSet.ncard =
          (G.induce (S₀ : Set V)ᶜ).edgeSet.ncard := by
        rw [hS'_coe, ncard_edgeSet_induce_compl_coneGraph_insert_none]
      have hS'_lb := indepDominationNumber_centralGraph_le_of_nonempty_isClique hS'_ne hS'_cl
      have hS'_priv_le :=
        privateNeighborIndicator_le_one (coneGraph G) (S' : Set (Option V))
      refine ⟨S', hS'_ne, hS'_cl, mem_insert_self _ _, ?_⟩
      omega

/-- Verbatim non-containment form of apex-clique attainment on `coneGraph G`: for every finite
connected graph `G` of order at least `3`, there exists a nonempty clique `S` of `coneGraph G` not
contained in `Set.range Option.some` attaining
`i(C(coneGraph G)) = S.card + |E((coneGraph G) - S)| + δ(P_{coneGraph G}(S))`. -/
theorem exists_isClique_coneGraph_not_subset_some_indepDominationNumber_centralGraph [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∃ S : Finset (Option V), S.Nonempty ∧ (coneGraph G).IsClique (S : Set (Option V)) ∧
      ¬ ((S : Set (Option V)) ⊆ Set.range Option.some) ∧
      (centralGraph (coneGraph G)).indepDominationNumber =
        S.card + ((coneGraph G).induce (S : Set (Option V))ᶜ).edgeSet.ncard +
          privateNeighborIndicator (coneGraph G) (S : Set (Option V)) := by
  obtain ⟨S, hS_ne, hS_cl, hnone, hS_eq⟩ :=
    exists_isClique_coneGraph_mem_none_indepDominationNumber_centralGraph G hconn hn
  refine ⟨S, hS_ne, hS_cl, fun hsub ↦ ?_, hS_eq⟩
  rcases hsub hnone with ⟨v, hv⟩
  cases hv

/-- For every finite connected graph `G` of order at least `3`, the independent domination number
of `centralGraph (coneGraph G)` equals `(centralGraph G).indepDominationNumber + 1`. -/
theorem indepDominationNumber_centralGraph_coneGraph [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (centralGraph (coneGraph G)).indepDominationNumber =
      (centralGraph G).indepDominationNumber + 1 := by
  classical
  let someEmb : V ↪ Option V := ⟨Option.some, Option.some_injective V⟩
  apply le_antisymm
  · obtain ⟨Y, hY_ne, hY_cl, hY_eq⟩ :=
      exists_nonempty_isClique_eq_indepDominationNumber_centralGraph G hconn hn
    let Y' : Finset (Option V) := insert none (Y.map someEmb)
    have hY'_coe : (Y' : Set (Option V)) = insert none (Option.some '' (Y : Set V)) := by
      simp [Y', someEmb]
    have hY'_ne : Y'.Nonempty := insert_nonempty _ _
    have hY'_cl : (coneGraph G).IsClique (Y' : Set (Option V)) := by
      rw [hY'_coe]
      exact isClique_coneGraph_insert_none hY_cl
    have hY'_card : Y'.card = Y.card + 1 := by
      have hnone_not : none ∉ Y.map someEmb := by simp [someEmb]
      rw [card_insert_of_notMem hnone_not, card_map]
    have hY'_edges : ((coneGraph G).induce (Y' : Set (Option V))ᶜ).edgeSet.ncard =
        (G.induce (Y : Set V)ᶜ).edgeSet.ncard := by
      rw [hY'_coe, ncard_edgeSet_induce_compl_coneGraph_insert_none]
    have hY'_priv : privateNeighborIndicator (coneGraph G) (Y' : Set (Option V)) =
        privateNeighborIndicator G (Y : Set V) := by
      rw [hY'_coe, privateNeighborIndicator_coneGraph_insert_none]
    have hle := indepDominationNumber_centralGraph_le_of_nonempty_isClique hY'_ne hY'_cl
    omega
  · obtain ⟨Z, _, hZ_cl, hZ_none, hZ_eq⟩ :=
      exists_isClique_coneGraph_mem_none_indepDominationNumber_centralGraph G hconn hn
    let Z' : Finset V := Z.preimage Option.some (Option.some_injective V).injOn
    have hZ_ins : insert none (Z'.map someEmb) = Z := by
      ext x
      rcases x with _ | v
      · simp [hZ_none]
      · simp [Z', someEmb]
    have hZ_coe : (Z : Set (Option V)) = insert none (Option.some '' (Z' : Set V)) := by
      rw [← hZ_ins]
      simp [someEmb]
    have hZ'_cl : G.IsClique (Z' : Set V) := by
      have hpre : (Z' : Set V) = Option.some ⁻¹' (Z : Set (Option V)) := by
        ext v
        simp [Z']
      rw [hpre]
      exact isClique_preimage_some_of_isClique_coneGraph hZ_cl
    have hZ_card : Z.card = Z'.card + 1 := by
      have hnone_not : none ∉ Z'.map someEmb := by simp [someEmb]
      rw [← hZ_ins, card_insert_of_notMem hnone_not, card_map]
    have hZ_edges : ((coneGraph G).induce (Z : Set (Option V))ᶜ).edgeSet.ncard =
        (G.induce (Z' : Set V)ᶜ).edgeSet.ncard := by
      rw [hZ_coe, ncard_edgeSet_induce_compl_coneGraph_insert_none]
    have hZ_priv : privateNeighborIndicator (coneGraph G) (Z : Set (Option V)) =
        privateNeighborIndicator G (Z' : Set V) := by
      rw [hZ_coe, privateNeighborIndicator_coneGraph_insert_none]
    have hle := indepDominationNumber_centralGraph_le_of_isClique hconn (by omega) hZ'_cl
    omega

end ConeRecurrence

/-! ### 3. Complete Graphs and Wheel Graphs -/

section CompleteAndWheelGraphs

private def coneGraphTopIsoTopFinSucc (r : ℕ) :
    coneGraph (⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin (r + 1))) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv i := by refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma indepDominationNumber_centralGraph_top_fin_three :
    (centralGraph (⊤ : SimpleGraph (Fin 3))).indepDominationNumber = 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hn : 3 ≤ Fintype.card (Fin 3) := by simp
  apply le_antisymm
  · let S : Finset (Fin 3) := {0}
    have hS_ne : S.Nonempty := singleton_nonempty 0
    have hS_cl : (⊤ : SimpleGraph (Fin 3)).IsClique (S : Set (Fin 3)) := fun _ _ _ _ huv ↦ huv
    have hS_priv : privateNeighborIndicator (⊤ : SimpleGraph (Fin 3)) (S : Set (Fin 3)) = 0 := by
      rw [privateNeighborIndicator_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
      rintro v ⟨hvS, hvN⟩
      have hv_ne : v ≠ 0 := by simpa [S] using hvS
      by_cases hv1 : v = 1
      · subst hv1
        have h2 : (2 : Fin 3) ∈ (S : Set (Fin 3)) :=
          hvN ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
        simp [S] at h2
      · have h1 : (1 : Fin 3) ∈ (S : Set (Fin 3)) :=
          hvN ▸ (show (⊤ : SimpleGraph (Fin 3)).Adj v 1 from hv1)
        simp [S] at h1
    have hS_edges : ((⊤ : SimpleGraph (Fin 3)).induce (S : Set (Fin 3))ᶜ).edgeSet.ncard = 1 :=
      ncard_edgeSet_induce_eq_one_of_pair_adj (u := 1) (v := 2)
        (by simp [S]) (by simp [S]) (by decide) fun ⟨val, isLt⟩ hxS ↦ by
          have h0 : val ≠ 0 := fun h ↦ hxS (by simp [S, h])
          rcases (by omega : val = 1 ∨ val = 2) with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
    have hle := indepDominationNumber_centralGraph_le_of_nonempty_isClique hS_ne hS_cl
    have hScard : S.card = 1 := card_singleton 0
    omega
  · obtain ⟨D', hD'_ne, _, _, hD'_eq⟩ :=
      exists_nonempty_isClique_indepDominationNumber_centralGraph
        (⊤ : SimpleGraph (Fin 3)) hconn hn
    have h1 : 1 ≤ D'.card := card_pos.mpr hD'_ne
    rcases eq_or_lt_of_le h1 with hcard1 | hcard2
    · have hsdiff : #(Finset.univ \ D') = 2 := by
        rw [card_sdiff_of_subset (subset_univ D'), card_univ]
        have : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
        omega
      obtain ⟨a, b, hab, hab_eq⟩ := card_eq_two.mp hsdiff
      have ha : a ∉ D' := by
        have : a ∈ Finset.univ \ D' := hab_eq ▸ mem_insert_self a {b}
        exact (mem_sdiff.mp this).2
      have hb : b ∉ D' := by
        have : b ∈ Finset.univ \ D' := hab_eq ▸ mem_insert_of_mem (mem_singleton_self b)
        exact (mem_sdiff.mp this).2
      have he₀ : s(⟨a, ha⟩, ⟨b, hb⟩) ∈
          ((⊤ : SimpleGraph (Fin 3)).induce (D' : Set (Fin 3))ᶜ).edgeSet := hab
      have hpos : 1 ≤ ((⊤ : SimpleGraph (Fin 3)).induce (D' : Set (Fin 3))ᶜ).edgeSet.ncard := by
        simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr he₀)
      omega
    · omega

/-- For every `n ≥ 3`, the independent domination number of the central graph of the complete graph
`⊤ : SimpleGraph (Fin n)` equals `n - 1`. -/
theorem indepDominationNumber_centralGraph_top_fin {n : ℕ} (hn : 3 ≤ n) :
    (centralGraph (⊤ : SimpleGraph (Fin n))).indepDominationNumber = n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact indepDominationNumber_centralGraph_top_fin_three
  | succ r hr ih =>
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hconn : (⊤ : SimpleGraph (Fin r)).Connected := connected_top
    have hcard : 3 ≤ Fintype.card (Fin r) := by simpa using hr
    rw [← (Iso.centralGraph (coneGraphTopIsoTopFinSucc r)).indepDominationNumber_eq,
      indepDominationNumber_centralGraph_coneGraph _ hconn hcard, ih]
    omega

/-- For every finite vertex type `V` with `3 ≤ Fintype.card V`, the independent domination number
of `centralGraph (⊤ : SimpleGraph V)` equals `Fintype.card V - 1`. -/
theorem indepDominationNumber_centralGraph_top {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) :
    (centralGraph (⊤ : SimpleGraph V)).indepDominationNumber = Fintype.card V - 1 := by
  let e : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin (Fintype.card V))) :=
    { toEquiv := Fintype.equivFin V
      map_rel_iff' := by simp [(Fintype.equivFin V).injective.eq_iff] }
  rw [(Iso.centralGraph e).indepDominationNumber_eq, indepDominationNumber_centralGraph_top_fin hn]

/-- Canonical graph isomorphism identifying `wheelGraph m` with `coneGraph (cycleGraph m)` on
`Option (Fin m)`. -/
def wheelGraphIsoConeGraphCycleGraph (m : ℕ) : wheelGraph m ≃g coneGraph (cycleGraph m) where
  toEquiv := Equiv.refl (Option (Fin m))
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp

@[simp]
theorem wheelGraphIsoConeGraphCycleGraph_apply (m : ℕ) (x : Option (Fin m)) :
    wheelGraphIsoConeGraphCycleGraph m x = x :=
  rfl

@[simp]
theorem wheelGraphIsoConeGraphCycleGraph_symm_apply (m : ℕ) (x : Option (Fin m)) :
    (wheelGraphIsoConeGraphCycleGraph m).symm x = x :=
  rfl

/-- For every `m ≥ 3`, the independent domination number of `centralGraph (wheelGraph m)` equals
`(centralGraph (cycleGraph m)).indepDominationNumber + 1`. -/
theorem indepDominationNumber_centralGraph_wheelGraph_eq_cycleGraph_add_one {m : ℕ}
    (hm : 3 ≤ m) :
    (centralGraph (wheelGraph m)).indepDominationNumber =
      (centralGraph (cycleGraph m)).indepDominationNumber + 1 := by
  have hconn : (cycleGraph m).Connected := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact connected_cycleGraph_add_one
  rw [(Iso.centralGraph (wheelGraphIsoConeGraphCycleGraph m)).indepDominationNumber_eq,
    indepDominationNumber_centralGraph_coneGraph (cycleGraph m) hconn (by simpa using hm)]

/-- For every `m ≥ 3`, the wheel graph `wheelGraph m` (of order `m + 1`, with hub `none` and rim
`cycleGraph m`) satisfies `(centralGraph (wheelGraph m)).indepDominationNumber = m`. -/
theorem indepDominationNumber_centralGraph_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    (centralGraph (wheelGraph m)).indepDominationNumber = m := by
  rw [indepDominationNumber_centralGraph_wheelGraph_eq_cycleGraph_add_one hm,
    indepDominationNumber_centralGraph_cycleGraph hm]
  omega

/-- For every `n ≥ 4`, the wheel graph `wheelGraph (n - 1)` of order `n` satisfies
`(centralGraph (wheelGraph (n - 1))).indepDominationNumber = n - 1`. -/
theorem indepDominationNumber_centralGraph_wheelGraph_order {n : ℕ} (hn : 4 ≤ n) :
    (centralGraph (wheelGraph (n - 1))).indepDominationNumber = n - 1 :=
  indepDominationNumber_centralGraph_wheelGraph (by omega)

/-- For every integer `n ≥ 4`, both the complete graph `K_n` (`⊤ : SimpleGraph (Fin n)`) and the
wheel graph `W_n` of order `n` (`wheelGraph (n - 1)` on `Option (Fin (n - 1))`) have central graphs
with independent domination number `n - 1`: `i(C(K_n)) = i(C(W_n)) = n - 1`. -/
theorem indepDominationNumber_centralGraph_top_and_wheelGraph {n : ℕ} (hn : 4 ≤ n) :
    (centralGraph (⊤ : SimpleGraph (Fin n))).indepDominationNumber =
        (centralGraph (wheelGraph (n - 1))).indepDominationNumber ∧
      (centralGraph (wheelGraph (n - 1))).indepDominationNumber = n - 1 := by
  have htop := indepDominationNumber_centralGraph_top_fin (n := n) (by omega)
  have hwheel := indepDominationNumber_centralGraph_wheelGraph_order hn
  exact ⟨htop.trans hwheel.symm, hwheel⟩

end CompleteAndWheelGraphs

end Papers.arxiv_2609_16357
