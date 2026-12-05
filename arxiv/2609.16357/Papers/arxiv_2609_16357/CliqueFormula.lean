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

public import PaperLib.Combinatorics.Domination.Independent
public import Papers.arxiv_2609_16357.Defs

/-!
# Clique Formula for the Independent Domination Number of Central Graphs

Closed clique-minimization formula for the independent domination number $i(\mathtt{C}(G))$ of the
central graph of a finite connected graph $G$ of order at least $3$, formalizing the foundational
characterization of Abel Cabrera-Martínez, José Luis López-Carmona, Ismael Rios-Villamar, and
Alejandro Serrano-Díaz, *Independent domination in central graphs* (`arXiv:2609.16357v1`).

Specifically, this module establishes:
* the edge-subdivision set $V_E(G)$ (`Set.range Sum.inr`) is an independent dominating set of
  $\mathtt{C}(G)$ whenever $G$ has no isolated vertices, giving $i(\mathtt{C}(G)) \le |E(G)|$ for
  every finite connected graph of order at least $2$;
* every nonempty clique $S \subseteq V(G)$ yields the upper bound
  $i(\mathtt{C}(G)) \le |S| + |E(G - S)| + \delta(P_G(S))$ by combining $S$ with the
  edge-subdivision vertices of $G - S$ and, when $P_G(S) \ne \emptyset$, one vertex of $P_G(S)$
  (extending also to $S = \emptyset$ on connected graphs of order at least $2$);
* for every finite connected graph $G$ of order at least $3$, an $i(\mathtt{C}(G))$-set maximizing
  its intersection with $V(G)$ intersects $V(G)$ in a nonempty clique $D'$ satisfying
  $\delta(P_G(D')) = 0$ and $i(\mathtt{C}(G)) = |D'| + |E(G - D')|$;
* consequently, for every finite connected graph $G$ of order at least $3$,
  $i(\mathtt{C}(G)) = \min \{|X| + |E(G - X)| + \delta(P_G(X)) : X \in \mathcal{C}l(G)\}$
  (where, following Section 1.1 of the source, $\mathcal{C}l(G)$ denotes the family of nonempty
  clique subsets of $V(G)$).

## Main declarations

* `SimpleGraph.isIndepDominatingSet_centralGraph_range_inr`: `Set.range Sum.inr` is an independent
  dominating set of `G.centralGraph` when `G` has no isolated vertices.
* `SimpleGraph.indepDominationNumber_centralGraph_le_ncard_edgeSet`:
  `G.centralGraph.indepDominationNumber ≤ G.edgeSet.ncard` for connected `G` with
  `2 ≤ Fintype.card V`.
* `SimpleGraph.indepDominationNumber_centralGraph_le_of_nonempty_isClique`: clique upper bound on
  `G.centralGraph.indepDominationNumber` for any nonempty clique `S`.
* `SimpleGraph.indepDominationNumber_centralGraph_le_of_isClique`: clique upper bound on
  `G.centralGraph.indepDominationNumber` for any (possibly empty) clique `S` when `G` is connected
  and `2 ≤ Fintype.card V`.
* `SimpleGraph.exists_nonempty_isClique_indepDominationNumber_centralGraph`: attainment of
  `G.centralGraph.indepDominationNumber` on a nonempty clique `D'` with vanishing
  `G.privateNeighborIndicator` when `G` is connected and `3 ≤ Fintype.card V`.
* `SimpleGraph.exists_nonempty_isClique_eq_indepDominationNumber_centralGraph`: attainment of the
  full clique objective `S.card + |E(G - S)| + δ(P_G(S))` on a nonempty clique `S`.
* `SimpleGraph.indepDominationNumber_centralGraph`: closed `sInf` formula for
  `G.centralGraph.indepDominationNumber` over nonempty cliques of `G`.

## Source correspondence

Anchored to `IndDomCentral_Article_.tex`:
* `\label{eq-1}`: `SimpleGraph.isIndepDominatingSet_centralGraph_range_inr`,
  `SimpleGraph.indepDominationNumber_centralGraph_le_ncard_edgeSet`,
  `SimpleGraph.indepDominationNumber_centralGraph_le_of_nonempty_isClique`,
  `SimpleGraph.indepDominationNumber_centralGraph_le_of_isClique`.
* `\label{eq-2}`: `SimpleGraph.exists_nonempty_isClique_indepDominationNumber_centralGraph`,
  `SimpleGraph.exists_nonempty_isClique_eq_indepDominationNumber_centralGraph`.
* `\label{theo-i-C(G)}`: `SimpleGraph.indepDominationNumber_centralGraph`.

-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_16357

/-! ### 1. Edge-Subdivision Independent Dominating Set $V_E(G)$ -/

section EdgeSetBound

variable {V : Type*}

/-- If `G` has no isolated vertices, the set `Set.range Sum.inr` of all edge-subdivision vertices
($V_E(G)$) is an independent dominating set of `centralGraph G`. -/
theorem isIndepDominatingSet_centralGraph_range_inr {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    (centralGraph G).IsIndepDominatingSet (Set.range Sum.inr) := by
  rw [isIndepDominatingSet_iff, isDominatingSet_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ _ hadj
    exact centralGraph_adj_inr_inr hadj
  · rintro (v | e) hz
    · obtain ⟨u, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hiso v)
      exact ⟨Sum.inr ⟨s(v, u), hadj⟩, ⟨⟨s(v, u), hadj⟩, rfl⟩, Sym2.mem_mk_left v u⟩
    · exact absurd ⟨e, rfl⟩ hz

/-- For every finite connected graph `G` on at least `2` vertices, the independent domination
number of `centralGraph G` is at most the number of edges `G.edgeSet.ncard`. -/
theorem indepDominationNumber_centralGraph_le_ncard_edgeSet [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (centralGraph G).indepDominationNumber ≤ G.edgeSet.ncard := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let E_fin : Finset (V ⊕ G.edgeSet) := (∅ : Finset V).disjSum Finset.univ
  have hcoe : (E_fin : Set (V ⊕ G.edgeSet)) = Set.range Sum.inr := by
    ext (v | e) <;> simp [E_fin]
  have hdom : (centralGraph G).IsIndepDominatingSet (E_fin : Set (V ⊕ G.edgeSet)) := by
    rw [hcoe]
    exact isIndepDominatingSet_centralGraph_range_inr hconn.preconnected.not_isIsolated
  have hcard : E_fin.card = G.edgeSet.ncard := by
    rw [card_disjSum, card_empty, zero_add, card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq hcard

end EdgeSetBound

/-! ### 2. Clique Upper Bound on $i(\mathtt{C}(G))$ -/

section CliqueUpperBound

variable {V : Type*}

/-- Finset of edges of `G` with neither endpoint in `S`, corresponding to $V_E(G - S)$. -/
private noncomputable def edgeSubComplFinset [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : Finset G.edgeSet := by
  classical exact Finset.univ.filter fun e : G.edgeSet ↦ ∀ x ∈ (e : Sym2 V), x ∉ S

private lemma mem_edgeSubComplFinset [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {e : G.edgeSet} :
    e ∈ edgeSubComplFinset G S ↔ ∀ x ∈ (e : Sym2 V), x ∉ S := by
  classical simp [edgeSubComplFinset]

private lemma card_edgeSubComplFinset [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    #(edgeSubComplFinset G S) = (G.induce (S : Set V)ᶜ).edgeSet.ncard := by
  have hinj₁ : Function.Injective (Subtype.val : G.edgeSet → Sym2 V) := Subtype.val_injective
  have hinj₂ : Function.Injective (Sym2.map (Subtype.val : ((S : Set V)ᶜ : Set V) → V)) :=
    Sym2.map.injective Subtype.val_injective
  have himg : Subtype.val '' (edgeSubComplFinset G S : Set G.edgeSet) =
      Sym2.map (Subtype.val : ((S : Set V)ᶜ : Set V) → V) '' (G.induce (S : Set V)ᶜ).edgeSet := by
    ext e
    simp only [Set.mem_image, mem_coe, mem_edgeSubComplFinset, Subtype.exists]
    constructor
    · rintro ⟨e₀, he, hall, rfl⟩
      induction e₀ using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, hall a (Sym2.mem_mk_left a b)⟩, ⟨b, hall b (Sym2.mem_mk_right a b)⟩),
          he, rfl⟩
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b =>
        refine ⟨s(a.1, b.1), he', fun x hx ↦ ?_, rfl⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact a.2
        · exact b.2
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hinj₁, himg,
    Set.ncard_image_of_injective _ hinj₂]

private lemma isIndepDominatingSet_disjSum_of_privateNeighborSet_eq_empty [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS_ne : S.Nonempty) (hS : G.IsClique (S : Set V))
    (hp : privateNeighborSet G (S : Set V) = ∅) :
    (centralGraph G).IsIndepDominatingSet
      ((S.disjSum (edgeSubComplFinset G S) : Finset (V ⊕ G.edgeSet)) :
        Set (V ⊕ G.edgeSet)) := by
  rw [isIndepDominatingSet_iff, isDominatingSet_iff]
  refine ⟨?_, ?_⟩
  · rintro (u | e₁) hu (v | e₂) hv hne hadj
    · simp only [mem_coe, inl_mem_disjSum] at hu hv
      exact hadj.2 (hS hu hv fun h ↦ hne (congrArg Sum.inl h))
    · simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, mem_edgeSubComplFinset] at hu hv
      exact hv u hadj hu
    · simp only [mem_coe, inr_mem_disjSum, inl_mem_disjSum, mem_edgeSubComplFinset] at hu hv
      exact hu v hadj hv
    · exact centralGraph_adj_inr_inr hadj
  · rintro (v | e) hz
    · have hvS : v ∉ S := by simpa using hz
      by_cases hiso : G.IsIsolated v
      · obtain ⟨u₀, hu₀⟩ := hS_ne
        exact ⟨Sum.inl u₀, by simp [hu₀], ⟨fun h ↦ hvS (h ▸ hu₀), hiso u₀⟩⟩
      · have hneq : G.neighborSet v ≠ (S : Set V) := fun hN ↦ by
          have hmem : v ∈ privateNeighborSet G (S : Set V) := ⟨hvS, hN⟩
          rw [hp] at hmem
          exact hmem
        by_cases hsub : (S : Set V) ⊆ G.neighborSet v
        · obtain ⟨w, hwN, hwS⟩ :=
            Set.not_subset.mp fun h ↦ hneq (Set.Subset.antisymm h hsub)
          let e₀ : G.edgeSet := ⟨s(v, w), hwN⟩
          have he₀ : e₀ ∈ edgeSubComplFinset G S := by
            rw [mem_edgeSubComplFinset]
            intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact hvS
            · exact hwS
          exact ⟨Sum.inr e₀, by simp [he₀], Sym2.mem_mk_left v w⟩
        · obtain ⟨u, huS, huN⟩ := Set.not_subset.mp hsub
          have huS' : u ∈ S := mem_coe.mp huS
          exact ⟨Sum.inl u, by simp [huS'], ⟨fun h ↦ hvS (h ▸ huS'), huN⟩⟩
    · have he : ¬ ∀ x ∈ (e : Sym2 V), x ∉ S := by
        simpa [mem_edgeSubComplFinset] using hz
      push Not at he
      obtain ⟨u, hue, huS⟩ := he
      exact ⟨Sum.inl u, by simp [huS], hue⟩

/-- For any nonempty clique `S` of a finite graph `G`,
`i(C(G)) ≤ |S| + |E(G - S)| + δ(P_G(S))`. -/
theorem indepDominationNumber_centralGraph_le_of_nonempty_isClique [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS_ne : S.Nonempty) (hS : G.IsClique (S : Set V)) :
    (centralGraph G).indepDominationNumber ≤
      S.card + (G.induce (S : Set V)ᶜ).edgeSet.ncard + privateNeighborIndicator G (S : Set V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hp : (privateNeighborSet G (S : Set V)).Nonempty
  · obtain ⟨v₁, hv₁S, hv₁N⟩ := hp
    let T : Finset V := insert v₁ S
    have hT_ne : T.Nonempty := insert_nonempty v₁ S
    have hT_cl : G.IsClique (T : Set V) := by
      rw [coe_insert]
      refine hS.insert fun u hu _ ↦ ?_
      have hu' : u ∈ G.neighborSet v₁ := hv₁N ▸ hu
      exact hu'
    have hT_priv : privateNeighborSet G (T : Set V) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨hwT, hwN⟩
      have hwv₁ : G.Adj v₁ w := by
        have hv₁_mem : v₁ ∈ G.neighborSet w := hwN ▸ (by simp [T])
        exact hv₁_mem.symm
      have hwS : w ∈ (S : Set V) := hv₁N ▸ hwv₁
      exact hwT (by simp [T, hwS])
    have hT_edges : edgeSubComplFinset G T = edgeSubComplFinset G S := by
      ext ⟨e, he⟩
      simp only [mem_edgeSubComplFinset, mem_insert, not_or, T]
      refine ⟨fun h x hx ↦ (h x hx).2, fun h x hx ↦ ⟨?_, h x hx⟩⟩
      rintro rfl
      induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := he
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · have hbS : b ∈ (S : Set V) := hv₁N ▸ hab
          exact h b (Sym2.mem_mk_right x b) hbS
        · have haS : a ∈ (S : Set V) := hv₁N ▸ hab.symm
          exact h a (Sym2.mem_mk_left a x) haS
    have hdom :=
      isIndepDominatingSet_disjSum_of_privateNeighborSet_eq_empty hT_ne hT_cl hT_priv
    have hind : privateNeighborIndicator G (S : Set V) = 1 :=
      privateNeighborIndicator_eq_one_iff.mpr ⟨v₁, hv₁S, hv₁N⟩
    have hcard : #(T.disjSum (edgeSubComplFinset G T)) =
        S.card + (G.induce (S : Set V)ᶜ).edgeSet.ncard +
          privateNeighborIndicator G (S : Set V) := by
      rw [card_disjSum, hT_edges, card_edgeSubComplFinset, hind,
        card_insert_of_notMem hv₁S]
      omega
    exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq hcard
  · have hp_empty : privateNeighborSet G (S : Set V) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hp
    have hdom :=
      isIndepDominatingSet_disjSum_of_privateNeighborSet_eq_empty hS_ne hS hp_empty
    have hind : privateNeighborIndicator G (S : Set V) = 0 :=
      privateNeighborIndicator_eq_zero_iff.mpr hp_empty
    have hcard : #(S.disjSum (edgeSubComplFinset G S)) =
        S.card + (G.induce (S : Set V)ᶜ).edgeSet.ncard +
          privateNeighborIndicator G (S : Set V) := by
      rw [card_disjSum, card_edgeSubComplFinset, hind, Nat.add_zero]
    exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq hcard

/-- For any clique `S` (including `∅`) of a finite connected graph `G` on at least `2` vertices,
`i(C(G)) ≤ |S| + |E(G - S)| + δ(P_G(S))`. -/
theorem indepDominationNumber_centralGraph_le_of_isClique [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {S : Finset V} (hS : G.IsClique (S : Set V)) :
    (centralGraph G).indepDominationNumber ≤
      S.card + (G.induce (S : Set V)ᶜ).edgeSet.ncard + privateNeighborIndicator G (S : Set V) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · have he : (G.induce ((∅ : Finset V) : Set V)ᶜ).edgeSet.ncard = G.edgeSet.ncard := by
      rw [← card_edgeSubComplFinset]
      classical
      have huniv : edgeSubComplFinset G ∅ = Finset.univ := by
        ext e
        simp [mem_edgeSubComplFinset]
      rw [huniv, card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [card_empty, zero_add, he]
    exact (indepDominationNumber_centralGraph_le_ncard_edgeSet hconn hn).trans
      (Nat.le_add_right _ _)
  · exact indepDominationNumber_centralGraph_le_of_nonempty_isClique hS_ne hS

end CliqueUpperBound

/-! ### 3. Attainment on a Nonempty Clique with $P_G(D') = \emptyset$ -/

section CliqueAttainment

variable {V : Type*}

private lemma isClique_toLeft_of_isIndepSet_centralGraph {G : SimpleGraph V}
    {D : Finset (V ⊕ G.edgeSet)} (hD : (centralGraph G).IsIndepSet (D : Set (V ⊕ G.edgeSet))) :
    G.IsClique (D.toLeft : Set V) := by
  intro u hu v hv huv
  have huD : Sum.inl u ∈ D := mem_toLeft.mp hu
  have hvD : Sum.inl v ∈ D := mem_toLeft.mp hv
  have hnadj : ¬ (centralGraph G).Adj (Sum.inl u) (Sum.inl v) :=
    hD huD hvD (Sum.inl_injective.ne huv)
  rw [centralGraph_adj_inl_inl, compl_adj, not_and, not_not] at hnadj
  exact hnadj huv

private lemma toRight_eq_edgeSubComplFinset_of_isIndepDominatingSet_centralGraph [Fintype V]
    {G : SimpleGraph V} {D : Finset (V ⊕ G.edgeSet)}
    (hD : (centralGraph G).IsIndepDominatingSet (D : Set (V ⊕ G.edgeSet))) :
    D.toRight = edgeSubComplFinset G D.toLeft := by
  ext e
  rw [mem_toRight, mem_edgeSubComplFinset]
  constructor
  · intro heD x hxe hxD
    have hxD' : Sum.inl x ∈ D := mem_toLeft.mp hxD
    exact hD.isIndepSet hxD' heD Sum.inl_ne_inr hxe
  · intro hall
    by_contra heD
    obtain ⟨z, hzD, hadj⟩ :=
      ((centralGraph G).isDominatingSet_iff (D : Set (V ⊕ G.edgeSet))).mp hD.isDominatingSet
        (Sum.inr e) heD
    rcases z with x | e'
    · exact hall x hadj (mem_toLeft.mpr hzD)
    · exact centralGraph_adj_inr_inr hadj

private lemma privateNeighborSet_toLeft_eq_empty_of_isIndepDominatingSet_centralGraph
    {G : SimpleGraph V} {D : Finset (V ⊕ G.edgeSet)}
    (hD : (centralGraph G).IsIndepDominatingSet (D : Set (V ⊕ G.edgeSet))) :
    privateNeighborSet G (D.toLeft : Set V) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨hvD, hvN⟩
  have hv_notMem : Sum.inl v ∉ D := fun h ↦ hvD (mem_toLeft.mpr h)
  obtain ⟨z, hzD, hadj⟩ :=
    ((centralGraph G).isDominatingSet_iff (D : Set (V ⊕ G.edgeSet))).mp hD.isDominatingSet
      (Sum.inl v) hv_notMem
  rcases z with u | ⟨e, he⟩
  · have hu_mem : u ∈ G.neighborSet v := hvN.symm ▸ mem_toLeft.mpr hzD
    exact hadj.2 hu_mem
  · induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := he
      rcases Sym2.mem_iff.mp hadj with rfl | rfl
      · have hb : Sum.inl b ∈ D := mem_toLeft.mp (mem_coe.mp (hvN ▸ hab))
        exact hD.isIndepSet hb hzD Sum.inl_ne_inr (Sym2.mem_mk_right v b)
      · have ha : Sum.inl a ∈ D := mem_toLeft.mp (mem_coe.mp (hvN ▸ hab.symm))
        exact hD.isIndepSet ha hzD Sum.inl_ne_inr (Sym2.mem_mk_left a v)

private lemma card_add_ncard_edgeSet_induce_compl_le_ncard_edgeSet [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) {B : Finset V}
    (hB : G.IsClique (B : Set V)) (hB_card : 2 ≤ B.card) :
    B.card + (G.induce (B : Set V)ᶜ).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have h_ident := IsClique.ncard_edgeSet_induce_compl_add_sum_degree hB
  have hedge : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hedge]
  have hdeg_ge : ∀ v ∈ B, B.card - 1 ≤ G.degree v := fun v hv ↦ by
    have hsub : B.erase v ⊆ G.neighborFinset v := fun u hu ↦ by
      rw [mem_neighborFinset]
      exact hB hv (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm
    have hcard_erase : #(B.erase v) = B.card - 1 := card_erase_of_mem hv
    rw [← G.card_neighborFinset_eq_degree v, ← hcard_erase]
    exact card_le_card hsub
  have hsum_target : B.card + B.card.choose 2 ≤ ∑ v ∈ B, G.degree v := by
    rcases eq_or_lt_of_le hB_card with h2 | h3
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2.symm
      have hc_ex : ∃ c : V, c ∉ ({a, b} : Finset V) := by
        by_contra! hall
        have hle : Fintype.card V ≤ #({a, b} : Finset V) :=
          (Finset.card_univ (α := V)) ▸ card_le_card fun x _ ↦ hall x
        rw [card_pair hab] at hle
        omega
      obtain ⟨c, hc⟩ := hc_ex
      obtain ⟨p⟩ := hconn.preconnected a c
      have hex_edge : ∀ {x z : V} (q : G.Walk x z), x ∈ ({a, b} : Finset V) →
          z ∉ ({a, b} : Finset V) →
          ∃ u ∈ ({a, b} : Finset V), ∃ w ∉ ({a, b} : Finset V), G.Adj u w := by
        intro x z q hx hz
        induction q with
        | nil => exact absurd hx hz
        | @cons x y _ hxy _ ih =>
          by_cases hy : y ∈ ({a, b} : Finset V)
          · exact ih hy hz
          · exact ⟨x, hx, y, hy, hxy⟩
      obtain ⟨u, huB, w, hwB, huw⟩ := hex_edge p (by simp) hc
      have hadj_ab : G.Adj a b := hB (by simp) (by simp) hab
      rw [card_pair hab, sum_pair hab]
      rcases mem_insert.mp huB with hua | hub
      · rw [hua] at huw
        have hbw : b ≠ w := fun h ↦ hwB (h ▸ by simp)
        have h2a : 2 ≤ G.degree a := by
          rw [← G.card_neighborFinset_eq_degree a, ← card_pair hbw]
          refine card_le_card fun z hz ↦ ?_
          rw [mem_neighborFinset]
          rcases mem_insert.mp hz with rfl | hzw
          · exact hadj_ab
          · exact mem_singleton.mp hzw ▸ huw
        have h1b : 1 ≤ G.degree b := hdeg_ge b (by simp) |>.trans_eq' (by simp [card_pair hab])
        have hc2 : (2 : ℕ).choose 2 = 1 := by decide
        omega
      · rw [mem_singleton.mp hub] at huw
        have haw : a ≠ w := fun h ↦ hwB (h ▸ by simp)
        have h2b : 2 ≤ G.degree b := by
          rw [← G.card_neighborFinset_eq_degree b, ← card_pair haw]
          refine card_le_card fun z hz ↦ ?_
          rw [mem_neighborFinset]
          rcases mem_insert.mp hz with rfl | hzw
          · exact hadj_ab.symm
          · exact mem_singleton.mp hzw ▸ huw
        have h1a : 1 ≤ G.degree a := hdeg_ge a (by simp) |>.trans_eq' (by simp [card_pair hab])
        have hc2 : (2 : ℕ).choose 2 = 1 := by decide
        omega
    · have hsum_lb : B.card * (B.card - 1) ≤ ∑ v ∈ B, G.degree v := by
        calc
          B.card * (B.card - 1) = ∑ _v ∈ B, (B.card - 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ v ∈ B, G.degree v := sum_le_sum hdeg_ge
      have hchoose : 2 * B.card.choose 2 = B.card * (B.card - 1) :=
        (Nat.choose_two_right B.card) ▸
          Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self B.card)
      have hmul : B.card * 2 ≤ B.card * (B.card - 1) :=
        Nat.mul_le_mul_left B.card (by omega)
      omega
  omega

/-- Every finite connected graph `G` of order at least `3` admits a nonempty clique `D'` whose
exact-neighborhood indicator `privateNeighborIndicator G D'` vanishes and for which
`(centralGraph G).indepDominationNumber = D'.card + (G.induce (D' : Set V)ᶜ).edgeSet.ncard`. -/
theorem exists_nonempty_isClique_indepDominationNumber_centralGraph [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∃ D' : Finset V, D'.Nonempty ∧ G.IsClique (D' : Set V) ∧
      privateNeighborIndicator G (D' : Set V) = 0 ∧
      (centralGraph G).indepDominationNumber =
        D'.card + (G.induce (D' : Set V)ᶜ).edgeSet.ncard := by
  classical
  let M : Finset (Finset (V ⊕ G.edgeSet)) :=
    {X ∈ (centralGraph G).indepDominatingFinsets |
      X.card = (centralGraph G).indepDominationNumber}
  have hM_ne : M.Nonempty := by
    obtain ⟨X₀, hX₀, hcard₀⟩ :=
      (centralGraph G).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    exact ⟨X₀, mem_filter.mpr ⟨((centralGraph G).mem_indepDominatingFinsets X₀).mpr hX₀, hcard₀⟩⟩
  obtain ⟨D, hDM, hD_max⟩ := exists_max_image M (fun X ↦ X.toLeft.card) hM_ne
  obtain ⟨hD_mem, hD_card⟩ := mem_filter.mp hDM
  have hD_dom : (centralGraph G).IsIndepDominatingSet (D : Set (V ⊕ G.edgeSet)) :=
    ((centralGraph G).mem_indepDominatingFinsets D).mp hD_mem
  have hD_cl : G.IsClique (D.toLeft : Set V) :=
    isClique_toLeft_of_isIndepSet_centralGraph hD_dom.isIndepSet
  have hD_right : D.toRight = edgeSubComplFinset G D.toLeft :=
    toRight_eq_edgeSubComplFinset_of_isIndepDominatingSet_centralGraph hD_dom
  have hD_priv : privateNeighborIndicator G (D.toLeft : Set V) = 0 :=
    privateNeighborIndicator_eq_zero_iff.mpr
      (privateNeighborSet_toLeft_eq_empty_of_isIndepDominatingSet_centralGraph hD_dom)
  have hD_eq : (centralGraph G).indepDominationNumber =
      D.toLeft.card + (G.induce (D.toLeft : Set V)ᶜ).edgeSet.ncard := by
    rw [← hD_card, ← card_toLeft_add_card_toRight (u := D), hD_right, card_edgeSubComplFinset]
  have hD_ne : D.toLeft.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have he_all : (G.induce ((∅ : Finset V) : Set V)ᶜ).edgeSet.ncard = G.edgeSet.ncard := by
      rw [← card_edgeSubComplFinset]
      have huniv : edgeSubComplFinset G ∅ = Finset.univ := by
        ext e; simp [mem_edgeSubComplFinset]
      rw [huniv, card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hi_eq_m : (centralGraph G).indepDominationNumber = G.edgeSet.ncard := by
      have htmp := hD_eq
      rw [h_empty, card_empty, zero_add, he_all] at htmp
      exact htmp
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₀⟩ : Nonempty V := inferInstance
    obtain ⟨w₀, hadj₀⟩ :=
      exists_adj_iff_not_isIsolated.mpr (hconn.preconnected.not_isIsolated v₀)
    have h2cl : G.IsClique (({v₀, w₀} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hadj₀
      · exact hadj₀.symm
      · exact absurd rfl hxy
    have h2_le_omega : 2 ≤ G.cliqueNum := by
      simpa [card_pair (G.ne_of_adj hadj₀)] using h2cl.card_le_cliqueNum
    obtain ⟨B, hB⟩ := G.exists_isNClique_cliqueNum
    have hB_card : 2 ≤ B.card := hB.card_eq ▸ h2_le_omega
    have hB_ne : B.Nonempty := card_pos.mp (by omega)
    have hB_priv : privateNeighborSet G (B : Set V) = ∅ :=
      privateNeighborIndicator_eq_zero_iff.mp
        (privateNeighborIndicator_eq_zero_of_isNClique_cliqueNum hB)
    let B' : Finset (V ⊕ G.edgeSet) := B.disjSum (edgeSubComplFinset G B)
    have hB'_dom : (centralGraph G).IsIndepDominatingSet (B' : Set (V ⊕ G.edgeSet)) :=
      isIndepDominatingSet_disjSum_of_privateNeighborSet_eq_empty hB_ne hB.isClique hB_priv
    have hB'_le : B'.card ≤ G.edgeSet.ncard := by
      rw [card_disjSum, card_edgeSubComplFinset]
      exact card_add_ncard_edgeSet_induce_compl_le_ncard_edgeSet hconn hn hB.isClique hB_card
    have hB'_mem : B' ∈ M := mem_filter.mpr
      ⟨((centralGraph G).mem_indepDominatingFinsets B').mpr hB'_dom,
        le_antisymm (hB'_le.trans_eq hi_eq_m.symm)
          (indepDominationNumber_le_of_isIndepDominatingSet hB'_dom)⟩
    have hmax := hD_max B' hB'_mem
    simp only [B', toLeft_disjSum, h_empty, card_empty] at hmax
    omega
  exact ⟨D.toLeft, hD_ne, hD_cl, hD_priv, hD_eq⟩

/-- Every finite connected graph `G` of order at least `3` admits a nonempty clique `S` attaining
`(centralGraph G).indepDominationNumber = S.card + |E(G - S)| + δ(P_G(S))`. -/
theorem exists_nonempty_isClique_eq_indepDominationNumber_centralGraph [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ G.IsClique (S : Set V) ∧
      (centralGraph G).indepDominationNumber =
        S.card + (G.induce (S : Set V)ᶜ).edgeSet.ncard +
          privateNeighborIndicator G (S : Set V) := by
  obtain ⟨D', hne, hcl, hpriv, heq⟩ :=
    exists_nonempty_isClique_indepDominationNumber_centralGraph G hconn hn
  exact ⟨D', hne, hcl, by rw [hpriv, Nat.add_zero, heq]⟩

/-- Closed formula for the independent domination number of the central graph of a finite connected
graph `G` of order at least `3`: `i(C(G))` equals the minimum of
`|X| + |E(G - X)| + δ(P_G(X))` over all nonempty cliques `X` of `G`. -/
theorem indepDominationNumber_centralGraph [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    (centralGraph G).indepDominationNumber =
      sInf ((fun X : Finset V ↦ X.card + (G.induce (X : Set V)ᶜ).edgeSet.ncard +
        privateNeighborIndicator G (X : Set V)) ''
        {X : Finset V | X.Nonempty ∧ G.IsClique (X : Set V)}) := by
  obtain ⟨S, hS_ne, hS_cl, hS_eq⟩ :=
    exists_nonempty_isClique_eq_indepDominationNumber_centralGraph G hconn hn
  apply le_antisymm
  · refine le_csInf ⟨_, ⟨S, ⟨hS_ne, hS_cl⟩, rfl⟩⟩ ?_
    rintro _ ⟨X, ⟨hX_ne, hX_cl⟩, rfl⟩
    exact indepDominationNumber_centralGraph_le_of_nonempty_isClique hX_ne hX_cl
  · rw [hS_eq]
    exact Nat.sInf_le ⟨S, ⟨hS_ne, hS_cl⟩, rfl⟩

end CliqueAttainment

end Papers.arxiv_2609_16357
