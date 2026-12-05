module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sogol Jahanbekam, "Spanning Trees with Many
   Leaves in Graphs of Minimum Degree at Least 7", arXiv:2609.30354 (v1),
   https://arxiv.org/abs/2609.30354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.StepDomination
public import Papers.arxiv_2609_30354.Expansion

/-!
# Equivalence Between Maximum-Leaf Spanning Trees and Connected Domination

This module formalizes the Section 1 equivalence from Sogol Jahanbekam, *Spanning Trees with Many
Leaves in Graphs of Minimum Degree at Least 7* (`arXiv:2609.30354v1`, line 31): for connected
`n`-vertex graphs (`n ≥ 3`), a graph has a spanning tree with at least `m` leaves if and only if
its connected domination number `γ_c(G)` (`SimpleGraph.connectedDominationNumber`) is at most
`n - m`, and consequently `n - l(n, δ)` equals the maximum connected domination number among
connected `n`-vertex simple graphs of minimum degree at least `δ`.

## Main declarations

- `Papers.«arxiv-2609.30354».internalNodes_isConnectedDominatingSet`
- `Papers.«arxiv-2609.30354».hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le`
- `Papers.«arxiv-2609.30354».connectedDominationBound_eq_sSup_connectedDominationNumber`

## Source correspondence

- `jahanbekam-delta7-general.tex`, Section 1 (line 31):
  `hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le`,
  `connectedDominationBound_eq_sSup_connectedDominationNumber`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30354

open SimpleGraph

section ConnectedDominationEquivalence

variable {V : Type*} [Fintype V]

private theorem internalNodes_nonempty_of_three_le {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    T.internalNodes.Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hleaves : T.leaves = Finset.univ := by
    have hsum := T.card_leaves_add_card_internalNodes
    rw [hemp, Finset.card_empty, add_zero] at hsum
    exact Finset.eq_univ_of_card T.leaves hsum
  have hall_one : ∀ v : V, T.degree v = 1 := fun v ↦
    mem_leaves_iff.mp (hleaves ▸ Finset.mem_univ v)
  have hhand : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := by
    have := hT.card_edgeFinset
    omega
  have hsum : ∑ v : V, T.degree v = Fintype.card V := by
    simp [hall_one]
  omega

private theorem walk_interior_mem_internalNodes {T : SimpleGraph V}
    [DecidableRel T.Adj] {u v : V} (p : T.Walk u v) (hp : p.IsPath)
    (hu : u ∈ T.internalNodes) (hv : v ∈ T.internalNodes) :
    ∀ w ∈ p.support, w ∈ T.internalNodes := by
  classical
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | @cons a b c hab q ih =>
    intro w hw
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact hu
    · have hq : q.IsPath := hp.of_cons
      cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hwq
        exact hwq ▸ hv
      | @cons b d c hbd r =>
        have had : a ≠ d := by
          intro h
          subst h
          have ha_mem : a ∈ (Walk.cons hbd r).support := by
            rw [Walk.support_cons]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support r)
          have hnodup := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          exact hnodup.1 ha_mem
        have hb_deg : 2 ≤ T.degree b := by
          have hsub : ({a, d} : Finset V) ⊆ T.neighborFinset b := by
            intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [mem_neighborFinset]
            rcases hx with rfl | rfl
            · exact hab.symm
            · exact hbd
          have h2 : ({a, d} : Finset V).card = 2 := Finset.card_pair had
          rw [← card_neighborFinset_eq_degree]
          exact h2 ▸ Finset.card_le_card hsub
        have hb_int : b ∈ T.internalNodes := mem_internalNodes_iff.mpr (by omega)
        exact ih hq hb_int hv w hwq

/-- In any finite tree on at least `3` vertices, the set of internal (non-leaf) nodes is a
connected dominating set. -/
theorem internalNodes_isConnectedDominatingSet {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card V) :
    T.IsConnectedDominatingSet (T.internalNodes : Set V) := by
  classical
  have hne : T.internalNodes.Nonempty := internalNodes_nonempty_of_three_le hT hcard
  rw [isConnectedDominatingSet_iff]
  refine ⟨?_, ?_⟩
  · have : Nonempty (T.internalNodes : Set V) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.1 y.1
    have hmem : ∀ w ∈ p.support, w ∈ (T.internalNodes : Set V) :=
      walk_interior_mem_internalNodes p hp x.2 y.2
    exact ⟨p.induce (T.internalNodes : Set V) hmem⟩
  · intro v hv
    have hv_not : v ∉ T.internalNodes := hv
    have hv_leaf : v ∈ T.leaves := by
      rw [mem_leaves_iff]
      have hnot := mt mem_internalNodes_iff.mpr hv_not
      push Not at hnot
      exact hnot
    have hdeg1 : T.degree v = 1 := mem_leaves_iff.mp hv_leaf
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega :
      0 < (T.neighborFinset v).card)
    have huv : T.Adj v u := (mem_neighborFinset T v u).mp hu_mem
    refine ⟨u, ?_, huv⟩
    by_contra hu_not
    have hu_not' : u ∉ T.internalNodes := hu_not
    have hu_deg1 : T.degree u = 1 := by
      have hnot := mt mem_internalNodes_iff.mpr hu_not'
      push Not at hnot
      exact hnot
    obtain ⟨w, hw⟩ := hne
    have hwv : w ≠ v := fun h ↦ hv_not (h ▸ hw)
    have hwu : w ≠ u := fun h ↦ hu_not' (h ▸ hw)
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath v w
    cases p with
    | nil => exact hwv rfl
    | @cons _ b _ hvb q =>
      have hbu : b = u := by
        have hsub : T.neighborFinset v = {u} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hu_mem, fun x hx ↦ by
              by_contra hxu
              have h2 : ({x, u} : Finset V).card = 2 := Finset.card_pair hxu
              have hle : ({x, u} : Finset V).card ≤ (T.neighborFinset v).card :=
                Finset.card_le_card (by
                  intro z hz
                  rw [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl <;> assumption)
              rw [card_neighborFinset_eq_degree] at hle
              omega⟩
        have hb_mem : b ∈ T.neighborFinset v := (mem_neighborFinset T v b).mpr hvb
        rw [hsub, Finset.mem_singleton] at hb_mem
        exact hb_mem
      subst hbu
      cases q with
      | nil => exact hwu rfl
      | @cons _ c _ hbc r =>
        have hcv : c ≠ v := by
          intro h
          subst h
          have hnodup := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnodup
          apply hnodup.1
          rw [Walk.support_cons, List.mem_cons]
          exact Or.inr (Walk.start_mem_support r)
        have h2 : ({v, c} : Finset V).card = 2 := Finset.card_pair hcv.symm
        have hle : ({v, c} : Finset V).card ≤ (T.neighborFinset b).card :=
          Finset.card_le_card (by
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rw [mem_neighborFinset]
            rcases hz with rfl | rfl
            · exact hvb.symm
            · exact hbc)
        rw [card_neighborFinset_eq_degree] at hle
        omega

private theorem exists_spanningTree_of_isConnectedDominatingSet {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) {D : Finset V} (hD : G.IsConnectedDominatingSet (D : Set V)) :
    HasSpanningTreeWithLeaves G (Fintype.card V - D.card) := by
  classical
  have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD.nonempty)
  by_cases hD1 : D.card = 1
  · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hD1
    have hdom : ∀ w : V, w ≠ r → G.Adj r w := by
      intro w hwr
      have hw_not : w ∉ (D : Set V) := by
        intro hwD
        have : w ∈ D := hwD
        rw [hr, Finset.mem_singleton] at this
        exact hwr this
      obtain ⟨u, huD, hwu⟩ := hD.2 w hw_not
      have hu : u ∈ D := huD
      rw [hr, Finset.mem_singleton] at hu
      exact hu ▸ hwu.symm
    have hdeg_r : G.degree r = Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree]
      have hnb : G.neighborFinset r = Finset.univ.erase r := by
        ext w
        rw [mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.ne.symm, Finset.mem_univ w⟩, fun h ↦ hdom w h.1⟩
      rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hspan : (initialStar G r).IsSpanning := by
      intro w
      rw [← mem_vertFinset_iff, vertFinset_initialStar, Finset.mem_insert, mem_neighborFinset]
      by_cases hwr : w = r
      · exact Or.inl hwr
      · exact Or.inr (hdom w hwr)
    let T : G.SpanningTree :=
      ⟨(initialStar G r).spanningCoe, (initialStar G r).spanningCoe_le,
        ((initialStar G r).spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mpr
          (isSubtree_initialStar G r).isTree⟩
    refine ⟨T, ?_⟩
    have hleaves_eq : T.toSimpleGraph.leaves = treeLeaves (initialStar G r) := by
      ext v
      rw [mem_leaves_iff, mem_treeLeaves_iff]
      simp only [hspan v, true_and]
      have hdeg_eq : T.toSimpleGraph.degree v = subDegree (initialStar G r) v := by
        rw [← card_neighborFinset_eq_degree, subDegree_def]
        congr 1; ext w
        rw [mem_neighborFinset, mem_subNeighborFinset_iff]
        rfl
      rw [hdeg_eq]
    rw [hleaves_eq, ← yCount_def, yCount_initialStar G (by omega), hdeg_r, hD1]
  · have hD2 : 2 ≤ D.card := by omega
    obtain ⟨TD⟩ := hD.1.nonempty_spanningTree
    let T₀ : G.Subgraph :=
      { verts := (D : Set V)
        Adj := fun a b ↦ ∃ (ha : a ∈ D) (hb : b ∈ D), TD.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩
        adj_sub := by
          rintro a b ⟨ha, hb, hadj⟩
          exact TD.le hadj
        edge_vert := by
          rintro a b ⟨ha, _, _⟩
          exact ha
        symm := ⟨by
          rintro a b ⟨ha, hb, hadj⟩
          exact ⟨hb, ha, hadj.symm⟩⟩ }
    have hT₀_iso : TD.toSimpleGraph ≃g T₀.coe :=
      { toEquiv := Equiv.refl (D : Set V)
        map_rel_iff' := by
          intro x y
          change (∃ (ha : x.1 ∈ D) (hb : y.1 ∈ D), TD.toSimpleGraph.Adj ⟨x.1, ha⟩ ⟨y.1, hb⟩) ↔
            TD.toSimpleGraph.Adj x y
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨x.2, y.2, h⟩⟩ }
    have hT₀_sub : T₀.IsSubtree := hT₀_iso.isTree_iff.mp TD.isTree
    have hT₀_card : 2 ≤ (vertFinset T₀).card := by
      have hvf : vertFinset T₀ = D := by
        ext v; simp [T₀]
      rw [hvf]
      exact hD2
    let S : Finset V := Finset.univ \ D
    let f : V → V := fun w ↦
      if h : ∃ u ∈ (D : Set V), G.Adj w u then Classical.choose h else w
    have hS : ∀ w ∈ S, w ∉ T₀.verts ∧ f w ∈ T₀.verts ∧ G.Adj (f w) w := by
      intro w hw
      have hwD : w ∉ D := (Finset.mem_sdiff.mp hw).2
      have hex : ∃ u ∈ (D : Set V), G.Adj w u := hD.2 w hwD
      have hspec := Classical.choose_spec hex
      refine ⟨hwD, ?_, ?_⟩
      · simp only [f, hex, ↓reduceDIte]
        exact hspec.1
      · simp only [f, hex, ↓reduceDIte]
        exact hspec.2.symm
    let Tfin : G.Subgraph := attachPendant T₀ S f
    have hTfin_sub : Tfin.IsSubtree := isSubtree_attachPendant hT₀_sub S f
    have hTfin_span : Tfin.IsSpanning := by
      intro w
      rw [← mem_vertFinset_iff, vertFinset_attachPendant hS]
      have hvf : vertFinset T₀ = D := by ext v; simp [T₀]
      rw [hvf, Finset.union_sdiff_of_subset (Finset.subset_univ D)]
      exact Finset.mem_univ w
    let T : G.SpanningTree :=
      ⟨Tfin.spanningCoe, Tfin.spanningCoe_le,
        (Tfin.spanningCoeEquivCoeOfSpanning hTfin_span).isTree_iff.mpr hTfin_sub.isTree⟩
    refine ⟨T, ?_⟩
    have hleaves_eq : T.toSimpleGraph.leaves = treeLeaves Tfin := by
      ext v
      rw [mem_leaves_iff, mem_treeLeaves_iff]
      simp only [hTfin_span v, true_and]
      have hdeg_eq : T.toSimpleGraph.degree v = subDegree Tfin v := by
        rw [← card_neighborFinset_eq_degree, subDegree_def]
        congr 1; ext w
        rw [mem_neighborFinset, mem_subNeighborFinset_iff]
        rfl
      rw [hdeg_eq]
    have hS_sub : S ⊆ treeLeaves Tfin := by
      rw [treeLeaves_attachPendant hT₀_sub.connected hT₀_card hS]
      exact Finset.subset_union_right
    have hS_card : S.card = Fintype.card V - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
    rw [hleaves_eq, ← hS_card]
    exact Finset.card_le_card hS_sub

/-- Section 1 equivalence (line 31): for any connected finite graph `G` on at least `3` vertices
and any `m ≤ |V|`, `G` has a spanning tree with at least `m` leaves if and only if its connected
domination number `γ_c(G)` is at most `|V| - m`. -/
theorem hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {m : ℕ} (hm : m ≤ Fintype.card V) :
    HasSpanningTreeWithLeaves G m ↔
      G.connectedDominationNumber ≤ ((Fintype.card V - m : ℕ) : ℕ∞) := by
  classical
  constructor
  · rintro ⟨T, hTm⟩
    have hcds_T :
        T.toSimpleGraph.IsConnectedDominatingSet (T.toSimpleGraph.internalNodes : Set V) :=
      internalNodes_isConnectedDominatingSet T.isTree hcard
    have hcds_G : G.IsConnectedDominatingSet (T.toSimpleGraph.internalNodes : Set V) :=
      hcds_T.of_le T.le
    have hle := hcds_G.connectedDominationNumber_le_card
    have hsum := T.toSimpleGraph.card_leaves_add_card_internalNodes
    have hcard_le : T.toSimpleGraph.internalNodes.card ≤ Fintype.card V - m := by omega
    exact hle.trans (Nat.cast_le.mpr hcard_le)
  · intro hdom
    obtain ⟨D, hD_step, hD_toNat, hD_coe⟩ := hconn.exists_isConnectedStepDominatingSet_card_eq 1
    have hD : G.IsConnectedDominatingSet (D : Set V) :=
      (G.isConnectedStepDominatingSet_one_iff (D : Set V)).mp hD_step
    have hD_le : D.card ≤ Fintype.card V - m := by
      have : (D.card : ℕ∞) ≤ ((Fintype.card V - m : ℕ) : ℕ∞) := by
        rw [hD_coe, ← connectedDominationNumber_def]
        exact hdom
      exact Nat.cast_le.mp this
    obtain ⟨T, hT⟩ := exists_spanningTree_of_isConnectedDominatingSet hcard hD
    exact ⟨T, le_trans (by omega) hT⟩

/-- Section 1 equivalence (line 31): for `3 ≤ n` and `δ < n`, `n - l(n, δ)` equals the largest
connected domination number among connected `n`-vertex graphs of minimum degree at least `δ`. -/
theorem connectedDominationBound_eq_sSup_connectedDominationNumber {n δ : ℕ} (hn : 3 ≤ n)
    (hδn : δ < n) :
    connectedDominationBound n δ =
      sSup {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ δ ≤ G.minDegree ∧ G.connectedDominationNumber.toNat = k} := by
  set K : Set ℕ :=
    {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ δ ≤ G.minDegree ∧ G.connectedDominationNumber.toNat = k}
  have hK_nonempty : K.Nonempty := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hconn : (⊤ : SimpleGraph (Fin n)).Connected := connected_top
    have hmindeg : δ ≤ (⊤ : SimpleGraph (Fin n)).minDegree := by
      obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin n)).exists_minimal_degree_vertex
      rw [hv, ← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
        Finset.card_singleton, Fintype.card_fin]
      omega
    exact ⟨_, ⊤, inferInstance, hconn, hmindeg, rfl⟩
  have hK_bdd : BddAbove K := by
    refine ⟨n, ?_⟩
    rintro k ⟨G, _, hconn, _, rfl⟩
    have hle := hconn.connectedStepDominationNumber_le_card 1
    rw [Fintype.card_fin, ← connectedDominationNumber_def] at hle
    exact ENat.toNat_le_of_le_natCast hle
  rw [connectedDominationBound_def]
  apply le_antisymm
  · set s := sSup K
    have hs_le : s ≤ n := csSup_le hK_nonempty fun k hk ↦ by
      rcases hk with ⟨G, _, hconn, _, rfl⟩
      have hle := hconn.connectedStepDominationNumber_le_card 1
      rw [Fintype.card_fin, ← connectedDominationNumber_def] at hle
      exact ENat.toNat_le_of_le_natCast hle
    have hns_le : n - s ≤ maxLeafGuarantee n δ := by
      refine le_maxLeafGuarantee_of_forall (Nat.sub_le n s) fun G _ hconn hmindeg ↦ ?_
      have hk_mem : G.connectedDominationNumber.toNat ∈ K := ⟨G, inferInstance, hconn, hmindeg, rfl⟩
      have hk_le : G.connectedDominationNumber.toNat ≤ s := le_csSup hK_bdd hk_mem
      have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
      rw [hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le hconn (by omega) (by omega),
        hcard, Nat.sub_sub_self hs_le, ← hconn.coe_toNat_connectedDominationNumber]
      exact Nat.cast_le.mpr hk_le
    omega
  · refine csSup_le hK_nonempty ?_
    rintro k ⟨G, _, hconn, hmindeg, rfl⟩
    have hhas : HasSpanningTreeWithLeaves G (maxLeafGuarantee n δ) := by
      simpa [Fintype.card_fin] using hasSpanningTreeWithLeaves_maxLeafGuarantee hconn hmindeg
    have hle_n : maxLeafGuarantee n δ ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact maxLeafGuarantee_le_card n δ
    have hdom := (hasSpanningTreeWithLeaves_iff_connectedDominationNumber_le hconn
      (by rw [Fintype.card_fin]; exact hn) hle_n).mp hhas
    rw [Fintype.card_fin] at hdom
    exact ENat.toNat_le_of_le_natCast hdom

end ConnectedDominationEquivalence

end Papers.arxiv_2609_30354
