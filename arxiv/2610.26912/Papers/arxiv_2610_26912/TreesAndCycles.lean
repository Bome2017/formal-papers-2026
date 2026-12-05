module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minhui Li, Shumin Zhang, Fengming Dong,
   "Vertex Removal and Vertex-Edge Domination", arXiv:2610.26912 (v1),
   https://arxiv.org/abs/2610.26912. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26912.ForbiddenAndDistance
public import Papers.arxiv_2610_26912.ZeroAndCounting
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Trees and Fixed Vertices on Cycles

Section 2.4 (Theorem 2.21 and Theorem 2.22) from Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Nonemptiness of $V^0(T)$ for trees**:
  `veRemoveZero_nonempty_of_isTree` (Theorem 2.21: every tree $T$ on $n \ge 3$ vertices has
  $V^0(T) \ne \emptyset$).
- **Fixed vertices in $V^0(G)$ lie on cycles**:
  `exists_isCycle_of_mem_veFixedZero` (Theorem 2.22: if $v \in V_{\mathrm{fix}}^0(G)$, then there
  exists a cycle $C$ in $G$ containing $v$).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 2.4 (`lines 935–1055`): Theorem 2.21 and Theorem 2.22.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

section Helpers

variable {V : Type*}

private lemma mem_induce_closedNeighborSet {G : SimpleGraph V} {S : Set V} {u x : S} :
    x ∈ (G.induce S).closedNeighborSet u ↔ x.1 ∈ G.closedNeighborSet u.1 := by
  simp [mem_closedNeighborSet, Subtype.ext_iff]

end Helpers

/-! ### 1. Nonemptiness of $V^0(T)$ for Trees of Order at Least Three (Theorem 2.21) -/

section Trees

variable {V : Type*}

/-- Every tree $T$ on $n \ge 3$ vertices admits a vertex $v$ adjacent to at least one leaf and at
most one non-leaf vertex (the penultimate vertex of a longest path in $T$). -/
private lemma exists_penultimate_longest_path [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    ∃ (v a w : V), a ≠ w ∧ T.Adj v a ∧ T.Adj v w ∧
      ∀ z : V, T.Adj v z → z ≠ w → T.neighborSet z = {v} := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let L : Set ℕ := {k : ℕ | ∃ (x y : V) (p : T.Walk x y), p.IsPath ∧ p.length = k}
  have hLne : L.Nonempty := ⟨0, Classical.arbitrary V, Classical.arbitrary V, Walk.nil,
    Walk.IsPath.nil, rfl⟩
  have hLbdd : BddAbove L := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨x, y, p, hp, rfl⟩
    have hlen : p.length + 1 = p.support.length := p.length_support.symm
    have hcard := hp.support_nodup.length_le_card
    omega
  obtain ⟨x, y, p, hp, hplen⟩ := Nat.sSup_mem hLne hLbdd
  have hm2 : 2 ≤ sSup L := by
    by_contra! hlt2
    obtain ⟨u₀, _, u₁, _, u₂, _, h01, h02, h12⟩ := Finset.two_lt_card.mp
      (by rw [Finset.card_univ]; omega : 2 < (Finset.univ : Finset V).card)
    have hpath_one : ∀ {p1 p2 : V}, p1 ≠ p2 → T.Adj p1 p2 := by
      intro p1 p2 hne
      obtain ⟨q, hq⟩ := (hT.connected p1 p2).exists_isPath
      have hqle : q.length ≤ sSup L := le_csSup hLbdd ⟨p1, p2, q, hq, rfl⟩
      cases q with
      | nil => exact False.elim (hne rfl)
      | @cons _ b _ hadj q' =>
        cases q' with
        | nil => exact hadj
        | cons _ _ => simp only [Walk.length_cons] at hqle; omega
    have hadj01 := hpath_one h01
    have hadj12 := hpath_one h12
    have hadj20 := hpath_one h02.symm
    have hcyc : (Walk.cons hadj01 (Walk.cons hadj12 (Walk.cons hadj20 Walk.nil))).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [Walk.isPath_def]
        simp [h12, h01.symm, h02.symm]
      · simp [h01, h02, h12]
    exact hT.isAcyclic _ hcyc
  cases p with
  | nil => simp only [Walk.length_nil] at hplen; omega
  | @cons _ v _ hxa p₁ =>
    have hp₁ : p₁.IsPath := hp.of_cons
    have hx_not : x ∉ p₁.support := (List.nodup_cons.mp hp.support_nodup).1
    cases p₁ with
    | nil => simp only [Walk.length_cons, Walk.length_nil] at hplen; omega
    | @cons _ w _ hvw p₂ =>
      have hp₂ : p₂.IsPath := hp₁.of_cons
      have hv_not : v ∉ p₂.support := (List.nodup_cons.mp hp₁.support_nodup).1
      have hxw : x ≠ w := by
        intro h
        rw [h] at hx_not
        exact hx_not (List.mem_cons_of_mem v (Walk.start_mem_support p₂))
      refine ⟨v, x, w, hxw, hxa.symm, hvw, ?_⟩
      intro z hvz hzw
      have hz_not : z ∉ (Walk.cons hvw p₂).support := by
        intro hzsupp
        have hzsnd := hT.isAcyclic.eq_snd_of_adj_start hp₁ hvz hzsupp
        simp only [Walk.snd_cons] at hzsnd
        exact hzw hzsnd
      let q : T.Walk z y := Walk.cons hvz.symm (Walk.cons hvw p₂)
      have hq : q.IsPath := Walk.IsPath.cons hp₁ hz_not
      have hqlen : q.length = sSup L := by
        simp only [q, Walk.length_cons] at hplen ⊢; omega
      ext u
      simp only [mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun hzu ↦ ?_, fun h ↦ h ▸ hvz.symm⟩
      by_contra huv
      have hu_not : u ∉ q.support := by
        intro husupp
        have husnd := hT.isAcyclic.eq_snd_of_adj_start hq hzu husupp
        exact huv husnd
      let q' : T.Walk u y := Walk.cons hzu.symm q
      have hq' : q'.IsPath := Walk.IsPath.cons hq hu_not
      have hle := le_csSup hLbdd ⟨u, y, q', hq', rfl⟩
      simp only [q', Walk.length_cons] at hle
      omega

/-- **Theorem 2.21**: For any tree $T$ on $n \ge 3$ vertices,
$V^0(T) \ne \emptyset$. -/
theorem veRemoveZero_nonempty_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (veRemoveZero T).Nonempty := by
  classical
  obtain ⟨v, a, w, haw, hva, hvw, hleaf_set⟩ := exists_penultimate_longest_path hT hn
  have hleaf : ∀ z : V, T.Adj v z → z ≠ w → T.neighborFinset z = {v} := by
    intro z hvz hzw
    ext u
    have hmem := Set.ext_iff.mp (hleaf_set z hvz hzw) u
    simpa [mem_neighborFinset, mem_neighborSet] using hmem
  have ha_leaf : T.neighborFinset a = {v} := hleaf a hva haw
  have hdel_a_le : (T.deleteVertex a).vertexEdgeDominationNumber ≤
      T.vertexEdgeDominationNumber := by
    obtain ⟨S, hSdom, hScard⟩ := T.exists_isVertexEdgeDominatingSet_card_eq
    by_cases haS : a ∈ S
    · let S' : Finset {z : V // z ≠ a} := restrictFinsetToDeleteVertex a (insert v (S.erase a))
      have hS'dom : (T.deleteVertex a).IsVertexEdgeDominatingSet (S' : Set {z : V // z ≠ a}) := by
        intro x y hadj
        obtain ⟨s, hsS, hdoms⟩ := hSdom hadj
        by_cases hsa : s = a
        · have hxy_v : x.1 = v ∨ y.1 = v := by
            rcases hdoms with hx | hy
            · rcases (T.mem_closedNeighborSet s x.1).mp hx with h | h
              · exact False.elim (x.2 (h.trans hsa))
              · rw [hsa] at h
                have hmem : x.1 ∈ T.neighborFinset a := (T.mem_neighborFinset a x.1).mpr h
                rw [ha_leaf, Finset.mem_singleton] at hmem
                exact Or.inl hmem
            · rcases (T.mem_closedNeighborSet s y.1).mp hy with h | h
              · exact False.elim (y.2 (h.trans hsa))
              · rw [hsa] at h
                have hmem : y.1 ∈ T.neighborFinset a := (T.mem_neighborFinset a y.1).mpr h
                rw [ha_leaf, Finset.mem_singleton] at hmem
                exact Or.inr hmem
          have hv_mem : (⟨v, T.ne_of_adj hva⟩ : {z : V // z ≠ a}) ∈ S' :=
            mem_restrictFinsetToDeleteVertex.mpr (Finset.mem_insert_self v _)
          refine ⟨⟨v, T.ne_of_adj hva⟩, Finset.mem_coe.mpr hv_mem, ?_⟩
          rcases hxy_v with hxv | hyv
          · exact Or.inl (((T.deleteVertex a).mem_closedNeighborSet _ _).mpr
              (Or.inl (Subtype.ext hxv)))
          · exact Or.inr (((T.deleteVertex a).mem_closedNeighborSet _ _).mpr
              (Or.inl (Subtype.ext hyv)))
        · have hs_in : s ∈ insert v (S.erase a) :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hsa, Finset.mem_coe.mp hsS⟩)
          have hs_mem : (⟨s, hsa⟩ : {z : V // z ≠ a}) ∈ S' :=
            mem_restrictFinsetToDeleteVertex.mpr hs_in
          refine ⟨⟨s, hsa⟩, Finset.mem_coe.mpr hs_mem, ?_⟩
          rcases hdoms with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
      have hle := (T.deleteVertex a).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS'dom
      have hS'card : S'.card ≤ (insert v (S.erase a)).card :=
        card_restrictFinsetToDeleteVertex_le a _
      have hins : (insert v (S.erase a)).card ≤ (S.erase a).card + 1 :=
        Finset.card_insert_le _ _
      have herase : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
      omega
    · have hSmin : S ∈ T.minVertexEdgeDominatingSets :=
        (T.mem_minVertexEdgeDominatingSets S).mpr ⟨hSdom, hScard⟩
      have hS'dom := isVertexEdgeDominatingSet_deleteVertex_of_notMem hSmin haS
      have hle := (T.deleteVertex a).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS'dom
      have hS'card : (restrictFinsetToDeleteVertex a S).card ≤ S.card :=
        card_restrictFinsetToDeleteVertex_le a S
      omega
  by_cases hw_leaf : T.neighborFinset w = {v}
  · have hT1 : T.vertexEdgeDominationNumber = 1 := by
      refine le_antisymm ?_ ?_
      · have hS : T.IsVertexEdgeDominatingSet (({v} : Finset V) : Set V) := by
          intro x y hadj
          refine ⟨v, Finset.mem_singleton_self v, ?_⟩
          by_cases hxv : x = v
          · subst hxv; exact T.vertexEdgeDominates_self_left x y
          · obtain ⟨p, hp⟩ := (hT.connected v x).exists_isPath
            cases p with
            | nil => exact False.elim (hxv rfl)
            | @cons _ z _ hvz p' =>
              have hz_nb : T.neighborFinset z = {v} := by
                by_cases hzw : z = w
                · subst hzw; exact hw_leaf
                · exact hleaf z hvz hzw
              cases p' with
              | nil => exact T.vertexEdgeDominates_of_adj_left hvz
              | @cons _ z₂ _ hzz₂ p'' =>
                have hz₂v : z₂ = v := by
                  have hmem : z₂ ∈ T.neighborFinset z := (T.mem_neighborFinset z z₂).mpr hzz₂
                  rw [hz_nb, Finset.mem_singleton] at hmem
                  exact hmem
                exact False.elim ((List.nodup_cons.mp hp.support_nodup).1
                  (hz₂v ▸ List.mem_cons_of_mem z (Walk.start_mem_support p'')))
        exact (T.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans_eq
          (Finset.card_singleton v)
      · rw [one_le_vertexEdgeDominationNumber_iff]
        intro hbot; rw [hbot] at hva; exact hva
    have hdel_a_ge : 1 ≤ (T.deleteVertex a).vertexEdgeDominationNumber := by
      rw [one_le_vertexEdgeDominationNumber_iff]
      intro hbot
      have hadj : (T.deleteVertex a).Adj ⟨v, T.ne_of_adj hva⟩ ⟨w, haw.symm⟩ := hvw
      rw [hbot] at hadj; exact hadj
    exact ⟨a, by rw [mem_veRemoveZero]; omega⟩
  · by_cases hmulti : ∃ u ∈ T.neighborFinset v, u ≠ a ∧ u ≠ w
    · obtain ⟨u, hu_nb, hua, huw⟩ := hmulti
      have hvu : T.Adj v u := (T.mem_neighborFinset v u).mp hu_nb
      have hu_leaf : T.neighborFinset u = {v} := hleaf u hvu huw
      have hT_le : T.vertexEdgeDominationNumber ≤
          (T.deleteVertex a).vertexEdgeDominationNumber := by
        obtain ⟨S, hSdom, hScard⟩ := (T.deleteVertex a).exists_isVertexEdgeDominatingSet_card_eq
        have hS_G : T.IsVertexEdgeDominatingSet
            ((embedFinsetFromDeleteVertex a S : Finset V) : Set V) := by
          intro x y hadj
          by_cases hxa : x = a
          · subst hxa
            have hyv : y = v := by
              have hmem : y ∈ T.neighborFinset x := (T.mem_neighborFinset x y).mpr hadj
              rw [ha_leaf, Finset.mem_singleton] at hmem
              exact hmem
            subst hyv
            obtain ⟨s, hsS, hdoms⟩ := hSdom
              (x := ⟨y, T.ne_of_adj hva⟩) (y := ⟨u, hua⟩) hvu
            refine ⟨s.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨s.2, hsS⟩),
              Or.inr ?_⟩
            rcases hdoms with hv | hu
            · exact mem_deleteVertex_closedNeighborSet.mp hv
            · have hsu : u ∈ T.closedNeighborSet s.1 := mem_deleteVertex_closedNeighborSet.mp hu
              rcases (T.mem_closedNeighborSet s.1 u).mp hsu with h | h
              · subst h; exact (T.mem_closedNeighborSet s.1 y).mpr (Or.inr hvu.symm)
              · have hmem : s.1 ∈ T.neighborFinset u := (T.mem_neighborFinset u s.1).mpr h.symm
                rw [hu_leaf, Finset.mem_singleton] at hmem
                subst hmem
                exact T.self_mem_closedNeighborSet s.1
          · by_cases hya : y = a
            · subst hya
              have hxv : x = v := by
                have hmem : x ∈ T.neighborFinset y := (T.mem_neighborFinset y x).mpr hadj.symm
                rw [ha_leaf, Finset.mem_singleton] at hmem
                exact hmem
              subst hxv
              obtain ⟨s, hsS, hdoms⟩ := hSdom
                (x := ⟨x, T.ne_of_adj hva⟩) (y := ⟨u, hua⟩) hvu
              refine ⟨s.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨s.2, hsS⟩),
                Or.inl ?_⟩
              rcases hdoms with hv | hu
              · exact mem_deleteVertex_closedNeighborSet.mp hv
              · have hsu : u ∈ T.closedNeighborSet s.1 := mem_deleteVertex_closedNeighborSet.mp hu
                rcases (T.mem_closedNeighborSet s.1 u).mp hsu with h | h
                · subst h; exact (T.mem_closedNeighborSet s.1 x).mpr (Or.inr hvu.symm)
                · have hmem : s.1 ∈ T.neighborFinset u := (T.mem_neighborFinset u s.1).mpr h.symm
                  rw [hu_leaf, Finset.mem_singleton] at hmem
                  subst hmem
                  exact T.self_mem_closedNeighborSet s.1
            · obtain ⟨s, hsS, hdoms⟩ := hSdom (x := ⟨x, hxa⟩) (y := ⟨y, hya⟩) hadj
              refine ⟨s.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨s.2, hsS⟩), ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
              · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)
        have hle := T.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS_G
        simp only [card_embedFinsetFromDeleteVertex] at hle
        omega
      exact ⟨a, by rw [mem_veRemoveZero]; omega⟩
    · have hv_nb : T.neighborFinset v = {a, w} := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hvu ↦ ?_, fun h ↦ h.elim (· ▸ hva) (· ▸ hvw)⟩
        by_contra! hnot
        exact hmulti ⟨u, (T.mem_neighborFinset v u).mpr hvu, hnot.1, hnot.2⟩
      have hT_le_a1 := vertexEdgeDominationNumber_le_deleteVertex_add_one T a
      by_cases hcase_a : (T.deleteVertex a).vertexEdgeDominationNumber =
          T.vertexEdgeDominationNumber
      · exact ⟨a, hcase_a⟩
      · have hamin : a ∈ veRemoveMinus T := by rw [mem_veRemoveMinus]; omega
        have hv_not_plus : v ∉ veRemovePlus T := fun hvplus ↦
          (not_adj_of_mem_veRemovePlus_of_mem_veRemoveMinus hvplus hamin).2 hva
        by_cases hv_zero : v ∈ veRemoveZero T
        · exact ⟨v, hv_zero⟩
        · have hvmin : v ∈ veRemoveMinus T := by
            rcases (Set.ext_iff.mp (veRemove_union_eq_univ T) v).mpr (Set.mem_univ v) with
              (hm | hz) | hp
            · exact hm
            · exact False.elim (hv_zero hz)
            · exact False.elim (hv_not_plus hp)
          let H := T.induce {z : V | z ≠ w ∧ z ≠ v ∧ z ≠ a}
          have hH_le : H.vertexEdgeDominationNumber + 1 ≤
              (T.deleteVertex w).vertexEdgeDominationNumber := by
            obtain ⟨S, hSdom, hScard⟩ :=
              (T.deleteVertex w).exists_isVertexEdgeDominatingSet_card_eq
            have hv_ne_w : v ≠ w := T.ne_of_adj hvw
            have ha_ne_w : a ≠ w := haw
            obtain ⟨s₀, hs₀S, hdom₀⟩ := hSdom
              (x := ⟨v, hv_ne_w⟩) (y := ⟨a, ha_ne_w⟩) hva
            have hs₀_va : s₀.1 = v ∨ s₀.1 = a := by
              rcases hdom₀ with hv | ha
              · rcases (T.mem_closedNeighborSet s₀.1 v).mp
                  (mem_deleteVertex_closedNeighborSet.mp hv) with h | h
                · exact Or.inl h.symm
                · have hmem : s₀.1 ∈ T.neighborFinset v := (T.mem_neighborFinset v s₀.1).mpr h.symm
                  rw [hv_nb, Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with h1 | h2
                  · exact Or.inr h1
                  · exact False.elim (s₀.2 h2)
              · rcases (T.mem_closedNeighborSet s₀.1 a).mp
                  (mem_deleteVertex_closedNeighborSet.mp ha) with h | h
                · exact Or.inr h.symm
                · have hmem : s₀.1 ∈ T.neighborFinset a := (T.mem_neighborFinset a s₀.1).mpr h.symm
                  rw [ha_leaf, Finset.mem_singleton] at hmem
                  exact Or.inl hmem
            let SH : Finset {z : V | z ≠ w ∧ z ≠ v ∧ z ≠ a} :=
              Finset.univ.filter (fun z ↦ (⟨z.1, z.2.1⟩ : {u : V // u ≠ w}) ∈ S)
            have hSHdom : H.IsVertexEdgeDominatingSet (SH : Set _) := by
              intro x y hadj
              obtain ⟨s, hsS, hdoms⟩ := hSdom (x := ⟨x.1, x.2.1⟩) (y := ⟨y.1, y.2.1⟩) hadj
              have hs_ne : s.1 ≠ w ∧ s.1 ≠ v ∧ s.1 ≠ a := by
                refine ⟨s.2, ?_, ?_⟩
                · intro hsv
                  rcases hdoms with hx | hy
                  · rcases (T.mem_closedNeighborSet s.1 x.1).mp
                      (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
                    · exact x.2.2.1 (h.trans hsv)
                    · have hmem : x.1 ∈ T.neighborFinset v :=
                        (T.mem_neighborFinset v x.1).mpr (hsv ▸ h)
                      rw [hv_nb, Finset.mem_insert, Finset.mem_singleton] at hmem
                      rcases hmem with h1 | h2
                      · exact x.2.2.2 h1
                      · exact x.2.1 h2
                  · rcases (T.mem_closedNeighborSet s.1 y.1).mp
                      (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
                    · exact y.2.2.1 (h.trans hsv)
                    · have hmem : y.1 ∈ T.neighborFinset v :=
                        (T.mem_neighborFinset v y.1).mpr (hsv ▸ h)
                      rw [hv_nb, Finset.mem_insert, Finset.mem_singleton] at hmem
                      rcases hmem with h1 | h2
                      · exact y.2.2.2 h1
                      · exact y.2.1 h2
                · intro hsa
                  rcases hdoms with hx | hy
                  · rcases (T.mem_closedNeighborSet s.1 x.1).mp
                      (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
                    · exact x.2.2.2 (h.trans hsa)
                    · have hmem : x.1 ∈ T.neighborFinset a :=
                        (T.mem_neighborFinset a x.1).mpr (hsa ▸ h)
                      rw [ha_leaf, Finset.mem_singleton] at hmem
                      exact x.2.2.1 hmem
                  · rcases (T.mem_closedNeighborSet s.1 y.1).mp
                      (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
                    · exact y.2.2.2 (h.trans hsa)
                    · have hmem : y.1 ∈ T.neighborFinset a :=
                        (T.mem_neighborFinset a y.1).mpr (hsa ▸ h)
                      rw [ha_leaf, Finset.mem_singleton] at hmem
                      exact y.2.2.1 hmem
              refine ⟨⟨s.1, hs_ne⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_coe.mp hsS⟩), ?_⟩
              rw [vertexEdgeDominates_iff]
              rcases hdoms with hx | hy
              · exact Or.inl (mem_induce_closedNeighborSet.mpr
                  (mem_deleteVertex_closedNeighborSet.mp hx))
              · exact Or.inr (mem_induce_closedNeighborSet.mpr
                  (mem_deleteVertex_closedNeighborSet.mp hy))
            have hSH_lt : SH.card < S.card := by
              let emb : {z : V | z ≠ w ∧ z ≠ v ∧ z ≠ a} ↪ {u : V // u ≠ w} :=
                ⟨fun z ↦ ⟨z.1, z.2.1⟩,
                  fun z₁ z₂ (h : (⟨z₁.1, z₁.2.1⟩ : {u : V // u ≠ w}) = ⟨z₂.1, z₂.2.1⟩) ↦
                    Subtype.ext (congrArg (Subtype.val : {u : V // u ≠ w} → V) h)⟩
              have hsub : SH.map emb ⊂ S := by
                refine ⟨fun u hu ↦ ?_, fun hsub' ↦ ?_⟩
                · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hu
                  exact (Finset.mem_filter.mp hz).2
                · obtain ⟨z, _, hz⟩ := Finset.mem_map.mp (hsub' hs₀S)
                  have hval := congrArg (Subtype.val : {u : V // u ≠ w} → V) hz
                  dsimp [emb] at hval
                  rcases hs₀_va with h1 | h2
                  · exact z.2.2.1 (hval.trans h1)
                  · exact z.2.2.2 (hval.trans h2)
              have hlt := Finset.card_lt_card hsub
              rwa [Finset.card_map] at hlt
            have hle := H.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSHdom
            omega
          have hT_le_H : T.vertexEdgeDominationNumber ≤ H.vertexEdgeDominationNumber + 1 := by
            obtain ⟨SH, hSHdom, hSHcard⟩ := H.exists_isVertexEdgeDominatingSet_card_eq
            let emb : {z : V | z ≠ w ∧ z ≠ v ∧ z ≠ a} ↪ V :=
              ⟨Subtype.val, Subtype.val_injective⟩
            let D : Finset V := insert w (SH.map emb)
            have hDdom : T.IsVertexEdgeDominatingSet (D : Set V) := by
              intro x y hadj
              by_cases hxw : x = w
              · subst hxw
                exact ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
                  T.vertexEdgeDominates_self_left x y⟩
              · by_cases hyw : y = w
                · subst hyw
                  exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
                    T.vertexEdgeDominates_self_right x y⟩
                · by_cases hxva : x = v ∨ x = a
                  · refine ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                    rw [vertexEdgeDominates_iff]
                    rcases hxva with hxv | hxa
                    · exact Or.inl ((T.mem_closedNeighborSet w x).mpr (Or.inr (hxv ▸ hvw.symm)))
                    · have hyv : y = v := by
                        have hmem : y ∈ T.neighborFinset a :=
                          (T.mem_neighborFinset a y).mpr (hxa ▸ hadj)
                        rw [ha_leaf, Finset.mem_singleton] at hmem
                        exact hmem
                      exact Or.inr ((T.mem_closedNeighborSet w y).mpr (Or.inr (hyv ▸ hvw.symm)))
                  · by_cases hyva : y = v ∨ y = a
                    · refine ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
                      rw [vertexEdgeDominates_iff]
                      rcases hyva with hyv | hya
                      · exact Or.inr ((T.mem_closedNeighborSet w y).mpr (Or.inr (hyv ▸ hvw.symm)))
                      · have hxv : x = v := by
                          have hmem : x ∈ T.neighborFinset a :=
                            (T.mem_neighborFinset a x).mpr (hya ▸ hadj.symm)
                          rw [ha_leaf, Finset.mem_singleton] at hmem
                          exact hmem
                        exact Or.inl ((T.mem_closedNeighborSet w x).mpr (Or.inr (hxv ▸ hvw.symm)))
                    · push Not at hxva hyva
                      obtain ⟨s, hsSH, hdoms⟩ := hSHdom
                        (x := ⟨x, hxw, hxva.1, hxva.2⟩) (y := ⟨y, hyw, hyva.1, hyva.2⟩) hadj
                      refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                        (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsSH, rfl⟩)), ?_⟩
                      rw [vertexEdgeDominates_iff] at hdoms ⊢
                      rcases hdoms with hx | hy
                      · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
                      · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
            have hle := T.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
            have hDcard : D.card ≤ (SH.map emb).card + 1 :=
              (Finset.card_insert_le _ _).trans (by omega)
            rw [Finset.card_map, hSHcard] at hDcard
            omega
          have hw_not_plus : w ∉ veRemovePlus T := fun hwplus ↦
            (not_adj_of_mem_veRemovePlus_of_mem_veRemoveMinus hwplus hvmin).2 hvw.symm
          have hw_not_min : w ∉ veRemoveMinus T := by rw [mem_veRemoveMinus]; omega
          rcases (Set.ext_iff.mp (veRemove_union_eq_univ T) w).mpr (Set.mem_univ w) with
            (hm | hz) | hp
          · exact False.elim (hw_not_min hm)
          · exact ⟨w, hz⟩
          · exact False.elim (hw_not_plus hp)

end Trees

/-! ### 2. Fixed Vertices in $V^0(G)$ Lie on Cycles (Theorem 2.22) -/

section FixedVerticesOnCycles

variable {V : Type*}

/-- **Theorem 2.22**: Let $G$ be a graph and $v \in V(G)$. If
$v \in V_{\mathrm{fix}}^0(G)$, then there exists a cycle $C$ in $G$ containing $v$. -/
theorem exists_isCycle_of_mem_veFixedZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ veFixedZero G) :
    ∃ c : G.Walk v v, c.IsCycle := by
  classical
  obtain ⟨hvfix, hvzero⟩ := hv
  by_contra! hno_cyc
  let U := {w : V // w ≠ v}
  let G' := G.deleteVertex v
  have hno_reach : ∀ {u₁ u₂ : U}, G.Adj v u₁.1 → G.Adj v u₂.1 → u₁ ≠ u₂ →
      ¬ G'.Reachable u₁ u₂ := by
    intro u₁ u₂ hvu₁ hvu₂ hne hreach
    obtain ⟨q, hq⟩ := hreach.exists_isPath
    let emb : G' →g G := ⟨Subtype.val, fun h ↦ h⟩
    let qG : G.Walk u₁.1 u₂.1 := q.map emb
    have hqG : qG.IsPath := hq.map Subtype.val_injective
    have hv_not : v ∉ qG.support := by
      intro hvsupp
      rw [Walk.support_map, List.mem_map] at hvsupp
      obtain ⟨w, _, hwv⟩ := hvsupp
      exact w.2 hwv
    let c : G.Walk v v := Walk.cons hvu₁ (qG.concat hvu₂.symm)
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hqG.concat hv_not hvu₂.symm, ?_⟩
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (hmem | heq)
      · exact hv_not (Walk.fst_mem_support_of_mem_edges qG hmem)
      · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
        · exact u₂.2 h.symm
        · exact hne (Subtype.ext h)
    exact hno_cyc c hc
  let branch (u : V) : Set V :=
    {w : V | ∃ (hu : u ≠ v) (hw : w ≠ v), G'.Reachable ⟨u, hu⟩ ⟨w, hw⟩}
  let outside : Set V :=
    {w : V | ∃ hw : w ≠ v, ∀ u ∈ G.neighborFinset v,
      ∀ hu : u ≠ v, ¬ G'.Reachable ⟨u, hu⟩ ⟨w, hw⟩}
  let insSet (u : V) (A : Finset V) : Set ↑(insert v (branch u)) :=
    {z : ↑(insert v (branch u)) | z.1 = v ∨ z.1 ∈ A}
  have hbranch_disj : ∀ u₁ ∈ G.neighborFinset v, ∀ u₂ ∈ G.neighborFinset v,
      u₁ ≠ u₂ → Disjoint (branch u₁) (branch u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Set.disjoint_left]
    rintro w ⟨hu₁', hw, hr₁⟩ ⟨hu₂', _, hr₂⟩
    exact hno_reach ((G.mem_neighborFinset v u₁).mp hu₁) ((G.mem_neighborFinset v u₂).mp hu₂)
      (fun h ↦ hne (congrArg Subtype.val h)) (hr₁.trans hr₂.symm)
  have hbranch_adj_unique : ∀ u ∈ G.neighborFinset v, ∀ w ∈ branch u,
      G.Adj v w → w = u := by
    intro u hu w ⟨hu', hw, hr⟩ hvw
    by_contra hwu
    exact hno_reach ((G.mem_neighborFinset v u).mp hu) hvw
      (fun h ↦ hwu (congrArg Subtype.val h).symm) hr
  let c₀ := (G.induce outside).vertexEdgeDominationNumber
  obtain ⟨A₀, hA₀dom, hA₀card⟩ := (G.induce outside).exists_isVertexEdgeDominatingSet_card_eq
  let embOut : outside ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let A₀V : Finset V := A₀.map embOut
  let b (u : V) : ℕ := (G.induce (branch u)).vertexEdgeDominationNumber
  have ha_ex : ∀ u ∈ G.neighborFinset v, ∃ k : ℕ, ∃ A : Finset V,
      (A : Set V) ⊆ branch u ∧ A.card = k ∧
      (G.induce (insert v (branch u))).IsVertexEdgeDominatingSet (insSet u A) := by
    intro u _
    let Au : Finset V := Finset.univ.filter (fun z ↦ z ∈ branch u)
    refine ⟨Au.card, Au, fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2, rfl, ?_⟩
    intro x y hadj
    by_cases hxv : x.1 = v
    · refine ⟨x, Or.inl hxv, (G.induce _).vertexEdgeDominates_self_left x y⟩
    · refine ⟨x, Or.inr ?_, (G.induce _).vertexEdgeDominates_self_left x y⟩
      have hxbr : x.1 ∈ branch u := x.2.resolve_left hxv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbr⟩
  let a (u : V) : ℕ :=
    if hu : u ∈ G.neighborFinset v then Nat.find (ha_ex u hu) else 0
  have ha_spec : ∀ u (hu : u ∈ G.neighborFinset v), ∃ A : Finset V,
      (A : Set V) ⊆ branch u ∧ A.card = a u ∧
      (G.induce (insert v (branch u))).IsVertexEdgeDominatingSet (insSet u A) := by
    intro u hu
    have hspec := Nat.find_spec (ha_ex u hu)
    have ha_eq : a u = Nat.find (ha_ex u hu) := by simp only [a, hu, ↓reduceDIte]
    rwa [ha_eq]
  have ha_min : ∀ u (hu : u ∈ G.neighborFinset v) (A : Finset V),
      (A : Set V) ⊆ branch u →
      (G.induce (insert v (branch u))).IsVertexEdgeDominatingSet (insSet u A) →
      a u ≤ A.card := by
    intro u hu A hsub hdom
    have hle : Nat.find (ha_ex u hu) ≤ A.card := Nat.find_min' (ha_ex u hu) ⟨A, hsub, rfl, hdom⟩
    have ha_eq : a u = Nat.find (ha_ex u hu) := by simp only [a, hu, ↓reduceDIte]
    rwa [ha_eq]
  have hab_bounds : ∀ u ∈ G.neighborFinset v, a u ≤ b u ∧ b u ≤ a u + 1 := by
    intro u hu
    obtain ⟨Bu, hBudom, hBucard⟩ := (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq
    let embU : branch u ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let BuV : Finset V := Bu.map embU
    have hBuV_sub : (BuV : Set V) ⊆ branch u := by
      rintro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz)
      exact w.2
    have hBuV_dom : (G.induce (insert v (branch u))).IsVertexEdgeDominatingSet (insSet u BuV) := by
      intro x y hadj
      by_cases hxv : x.1 = v
      · refine ⟨x, Or.inl hxv, (G.induce _).vertexEdgeDominates_self_left x y⟩
      · by_cases hyv : y.1 = v
        · refine ⟨y, Or.inl hyv, (G.induce _).vertexEdgeDominates_self_right x y⟩
        · obtain ⟨s, hsBu, hdoms⟩ := hBudom
            (x := ⟨x.1, x.2.resolve_left hxv⟩) (y := ⟨y.1, y.2.resolve_left hyv⟩) hadj
          have hs_mem : s.1 ∈ BuV := Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsBu, rfl⟩
          refine ⟨⟨s.1, Or.inr s.2⟩, Or.inr hs_mem, ?_⟩
          rw [vertexEdgeDominates_iff]
          rcases hdoms with hx | hy
          · have hx' : (⟨x.1, x.2.resolve_left hxv⟩ : branch u).1 ∈ G.closedNeighborSet s.1 :=
              (@mem_induce_closedNeighborSet V G (branch u) s
                ⟨x.1, x.2.resolve_left hxv⟩).mp hx
            exact Or.inl ((@mem_induce_closedNeighborSet V G (insert v (branch u))
              ⟨s.1, Or.inr s.2⟩ x).mpr hx')
          · have hy' : (⟨y.1, y.2.resolve_left hyv⟩ : branch u).1 ∈ G.closedNeighborSet s.1 :=
              (@mem_induce_closedNeighborSet V G (branch u) s
                ⟨y.1, y.2.resolve_left hyv⟩).mp hy
            exact Or.inr ((@mem_induce_closedNeighborSet V G (insert v (branch u))
              ⟨s.1, Or.inr s.2⟩ y).mpr hy')
    have ha_le_b : a u ≤ b u := by
      have h1 := ha_min u hu BuV hBuV_sub hBuV_dom
      rw [Finset.card_map, hBucard] at h1
      exact h1
    obtain ⟨Au, hAusub, hAucard, hAudom⟩ := ha_spec u hu
    have hu_br : u ∈ branch u :=
      ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm,
       (G.ne_of_adj ((G.mem_neighborFinset v u).mp hu)).symm, Reachable.refl _⟩
    let Du : Finset (branch u) :=
      Finset.univ.filter (fun z : branch u ↦ z.1 ∈ insert u Au)
    have hDudom : (G.induce (branch u)).IsVertexEdgeDominatingSet (Du : Set (branch u)) := by
      intro x y hadj
      obtain ⟨s, hsins, hdoms⟩ := hAudom
        (x := ⟨x.1, Or.inr x.2⟩) (y := ⟨y.1, Or.inr y.2⟩) hadj
      by_cases hsv : s.1 = v
      · have hxy_u : x.1 = u ∨ y.1 = u := by
          rcases hdoms with hx | hy
          · rcases (G.mem_closedNeighborSet s.1 x.1).mp (mem_induce_closedNeighborSet.mp hx) with
              h | h
            · exact False.elim (x.2.2.1 (h.trans hsv))
            · exact Or.inl (hbranch_adj_unique u hu x.1 x.2 (hsv ▸ h))
          · rcases (G.mem_closedNeighborSet s.1 y.1).mp (mem_induce_closedNeighborSet.mp hy) with
              h | h
            · exact False.elim (y.2.2.1 (h.trans hsv))
            · exact Or.inr (hbranch_adj_unique u hu y.1 y.2 (hsv ▸ h))
        refine ⟨⟨u, hu_br⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩), ?_⟩
        rcases hxy_u with hxu | hyu
        · exact Or.inl (((G.induce (branch u)).mem_closedNeighborSet _ _).mpr
            (Or.inl (Subtype.ext hxu)))
        · exact Or.inr (((G.induce (branch u)).mem_closedNeighborSet _ _).mpr
            (Or.inl (Subtype.ext hyu)))
      · have hsAu : s.1 ∈ Au := hsins.resolve_left hsv
        have hsbr : s.1 ∈ branch u := hAusub (Finset.mem_coe.mpr hsAu)
        refine ⟨⟨s.1, hsbr⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_insert_of_mem hsAu⟩), ?_⟩
        rw [vertexEdgeDominates_iff]
        rcases hdoms with hx | hy
        · have hx' : (⟨x.1, Or.inr x.2⟩ : ↑(insert v (branch u))).1 ∈ G.closedNeighborSet s.1 :=
            (@mem_induce_closedNeighborSet V G (insert v (branch u)) s
              ⟨x.1, Or.inr x.2⟩).mp hx
          exact Or.inl ((@mem_induce_closedNeighborSet V G (branch u)
            ⟨s.1, hsbr⟩ x).mpr hx')
        · have hy' : (⟨y.1, Or.inr y.2⟩ : ↑(insert v (branch u))).1 ∈ G.closedNeighborSet s.1 :=
            (@mem_induce_closedNeighborSet V G (insert v (branch u)) s
              ⟨y.1, Or.inr y.2⟩).mp hy
          exact Or.inr ((@mem_induce_closedNeighborSet V G (branch u)
            ⟨s.1, hsbr⟩ y).mpr hy')
    have hb_le_a1 : b u ≤ a u + 1 := by
      have hle : b u ≤ Du.card :=
        (G.induce (branch u)).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDudom
      have hDucard : Du.card ≤ (insert u Au).card := by
        let embU : branch u ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : Du.map embU ⊆ insert u Au := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
          exact (Finset.mem_filter.mp hw).2
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_map] at h1
      have hcard_ins : (insert u Au).card ≤ Au.card + 1 := Finset.card_insert_le _ _
      rw [hAucard] at hcard_ins
      exact hle.trans (hDucard.trans hcard_ins)
    exact ⟨ha_le_b, hb_le_a1⟩
  have hG_ge : 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u ≤ G.vertexEdgeDominationNumber := by
    obtain ⟨S, hSdom, hScard⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
    have hvS : v ∈ S := hvfix S ((G.mem_minVertexEdgeDominatingSets S).mpr ⟨hSdom, hScard⟩)
    let S₀ : Finset outside := Finset.univ.filter (fun z : outside ↦ z.1 ∈ S)
    have hS₀dom : (G.induce outside).IsVertexEdgeDominatingSet (S₀ : Set outside) := by
      intro x y hadj
      obtain ⟨s, hsS, hdoms⟩ := hSdom hadj
      have hsout : s ∈ outside := by
        have hne : s ≠ v := by
          intro hsv; subst hsv
          rcases hdoms with hx | hy
          · rcases (G.mem_closedNeighborSet s x.1).mp hx with h | h
            · exact x.2.1 h
            · exact x.2.2 x.1 ((G.mem_neighborFinset s x.1).mpr h) x.2.1 (Reachable.refl _)
          · rcases (G.mem_closedNeighborSet s y.1).mp hy with h | h
            · exact y.2.1 h
            · exact y.2.2 y.1 ((G.mem_neighborFinset s y.1).mpr h) y.2.1 (Reachable.refl _)
        refine ⟨hne, fun u hu hu' hr ↦ ?_⟩
        rcases hdoms with hx | hy
        · rcases (G.mem_closedNeighborSet s x.1).mp hx with h | h
          · exact x.2.2 u hu hu' (h ▸ hr)
          · have hadj' : G'.Adj ⟨s, hne⟩ ⟨x.1, x.2.1⟩ := h
            exact x.2.2 u hu hu' (hr.trans hadj'.reachable)
        · rcases (G.mem_closedNeighborSet s y.1).mp hy with h | h
          · exact y.2.2 u hu hu' (h ▸ hr)
          · have hadj' : G'.Adj ⟨s, hne⟩ ⟨y.1, y.2.1⟩ := h
            exact y.2.2 u hu hu' (hr.trans hadj'.reachable)
      refine ⟨⟨s, hsout⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_coe.mp hsS⟩), ?_⟩
      rcases hdoms with hx | hy
      · exact Or.inl (mem_induce_closedNeighborSet.mpr hx)
      · exact Or.inr (mem_induce_closedNeighborSet.mpr hy)
    have hc₀_le : c₀ ≤ S₀.card :=
      (G.induce outside).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS₀dom
    let Su (u : V) : Finset V := S.filter (fun z ↦ z ∈ branch u)
    have ha_le_Su : ∀ u ∈ G.neighborFinset v, a u ≤ (Su u).card := by
      intro u hu
      refine ha_min u hu (Su u) (fun z hz ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2) ?_
      intro x y hadj
      by_cases hxv : x.1 = v
      · refine ⟨x, Or.inl hxv, (G.induce _).vertexEdgeDominates_self_left x y⟩
      · by_cases hyv : y.1 = v
        · refine ⟨y, Or.inl hyv, (G.induce _).vertexEdgeDominates_self_right x y⟩
        · have hxbr : x.1 ∈ branch u := x.2.resolve_left hxv
          have hybr : y.1 ∈ branch u := y.2.resolve_left hyv
          obtain ⟨s, hsS, hdoms⟩ := hSdom hadj
          by_cases hsv : s = v
          · subst hsv
            refine ⟨⟨s, Or.inl rfl⟩, Or.inl rfl, ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_induce_closedNeighborSet.mpr hx)
            · exact Or.inr (mem_induce_closedNeighborSet.mpr hy)
          · have hsbr : s ∈ branch u := by
              rcases hdoms with hx | hy
              · rcases (G.mem_closedNeighborSet s x.1).mp hx with h | h
                · exact h ▸ hxbr
                · obtain ⟨hu', hx', hr⟩ := hxbr
                  have hadj' : G'.Adj ⟨s, hsv⟩ ⟨x.1, hx'⟩ := h
                  exact ⟨hu', hsv, hr.trans hadj'.symm.reachable⟩
              · rcases (G.mem_closedNeighborSet s y.1).mp hy with h | h
                · exact h ▸ hybr
                · obtain ⟨hu', hy', hr⟩ := hybr
                  have hadj' : G'.Adj ⟨s, hsv⟩ ⟨y.1, hy'⟩ := h
                  exact ⟨hu', hsv, hr.trans hadj'.symm.reachable⟩
            refine ⟨⟨s, Or.inr hsbr⟩,
              Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hsS, hsbr⟩), ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_induce_closedNeighborSet.mpr hx)
            · exact Or.inr (mem_induce_closedNeighborSet.mpr hy)
    let S₀V : Finset V := S₀.map embOut
    have hS₀V_card : S₀V.card = S₀.card := Finset.card_map _
    have hS₀V_sub : S₀V ⊆ S := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact (Finset.mem_filter.mp hw).2
    have hdisj_all :
        Disjoint ({v} ∪ S₀V) ((G.neighborFinset v).biUnion Su) ∧
        Disjoint {v} S₀V ∧
        ((G.neighborFinset v : Set V)).PairwiseDisjoint Su := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz2
        have hzbr := (Finset.mem_filter.mp hzu).2
        rcases Finset.mem_union.mp hz1 with hzv | hz0
        · rw [Finset.mem_singleton] at hzv
          rcases hzbr with ⟨_, hzv', _⟩
          exact hzv' hzv
        · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz0
          exact w.2.2 u (by assumption) hzbr.choose hzbr.choose_spec.choose_spec
      · rw [Finset.disjoint_singleton_left]
        intro hv0
        obtain ⟨w, _, hwv⟩ := Finset.mem_map.mp hv0
        exact w.2.1 hwv
      · intro u₁ hu₁ u₂ hu₂ hne
        change Disjoint (Su u₁) (Su u₂)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact Set.disjoint_left.mp (hbranch_disj u₁ hu₁ u₂ hu₂ hne)
          (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
    have hsub_S : ({v} ∪ S₀V) ∪ (G.neighborFinset v).biUnion Su ⊆ S := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases Finset.mem_union.mp hz1 with hzv | hz0
        · rw [Finset.mem_singleton] at hzv; exact hzv ▸ hvS
        · exact hS₀V_sub hz0
      · obtain ⟨u, _, hzu⟩ := Finset.mem_biUnion.mp hz2
        exact (Finset.mem_filter.mp hzu).1
    have hcard_le := Finset.card_le_card hsub_S
    rw [Finset.card_union_of_disjoint hdisj_all.1,
      Finset.card_union_of_disjoint hdisj_all.2.1,
      Finset.card_singleton, hS₀V_card,
      Finset.card_biUnion hdisj_all.2.2] at hcard_le
    have hsum_le : ∑ u ∈ G.neighborFinset v, a u ≤ ∑ u ∈ G.neighborFinset v, (Su u).card :=
      Finset.sum_le_sum ha_le_Su
    omega
  let B_choice : V → Finset V := fun u ↦
    (Classical.choose (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hG'_le : G'.vertexEdgeDominationNumber ≤ c₀ + ∑ u ∈ G.neighborFinset v, b u := by
    let D' : Finset U :=
      Finset.univ.filter (fun z : U ↦
        z.1 ∈ A₀V ∨ ∃ u ∈ G.neighborFinset v, z.1 ∈ B_choice u)
    have hD'dom : G'.IsVertexEdgeDominatingSet (D' : Set U) := by
      intro x y hadj
      by_cases hxout : x.1 ∈ outside
      · have hyout : y.1 ∈ outside := by
          refine ⟨y.2, fun u hu hu' hr ↦ ?_⟩
          have hadj' : G'.Adj x y := hadj
          exact hxout.2 u hu hu' (hr.trans hadj'.symm.reachable)
        obtain ⟨s, hsA₀, hdoms⟩ := hA₀dom (x := ⟨x.1, hxout⟩) (y := ⟨y.1, hyout⟩) hadj
        have hsD' : (⟨s.1, s.2.1⟩ : U) ∈ D' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl
            (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsA₀, rfl⟩)⟩
        refine ⟨⟨s.1, s.2.1⟩, Finset.mem_coe.mpr hsD', ?_⟩
        rcases hdoms with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet.mp hx))
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet.mp hy))
      · obtain ⟨u, hu, hxbr⟩ : ∃ u ∈ G.neighborFinset v, x.1 ∈ branch u := by
          by_contra! hall
          exact hxout ⟨x.2, fun u hu hu' hr ↦ hall u hu ⟨hu', x.2, hr⟩⟩
        have hybr : y.1 ∈ branch u := by
          obtain ⟨hu', _, hr⟩ := hxbr
          have hadj' : G'.Adj x y := hadj
          exact ⟨hu', y.2, hr.trans hadj'.reachable⟩
        have hspec := Classical.choose_spec
          (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq
        obtain ⟨s, hsBu, hdoms⟩ := hspec.1 (x := ⟨x.1, hxbr⟩) (y := ⟨y.1, hybr⟩) hadj
        have hsB : s.1 ∈ B_choice u :=
          Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsBu, rfl⟩
        have hsD' : (⟨s.1, s.2.2.1⟩ : U) ∈ D' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, hu, hsB⟩⟩
        refine ⟨⟨s.1, s.2.2.1⟩, Finset.mem_coe.mpr hsD', ?_⟩
        rcases hdoms with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet.mp hx))
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet.mp hy))
    have hD'card : D'.card ≤ c₀ + ∑ u ∈ G.neighborFinset v, b u := by
      let embU : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hsub : D'.map embU ⊆ A₀V ∪ (G.neighborFinset v).biUnion B_choice := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        rcases (Finset.mem_filter.mp hw).2 with hz0 | ⟨u, hu, hzu⟩
        · exact Finset.mem_union_left _ hz0
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hzu⟩)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_map] at h1
      have h2 : (A₀V ∪ (G.neighborFinset v).biUnion B_choice).card ≤
          A₀V.card + ∑ u ∈ G.neighborFinset v, (B_choice u).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hA₀V_card : A₀V.card = c₀ := (Finset.card_map _).trans hA₀card
      have hsum_eq : ∑ u ∈ G.neighborFinset v, (B_choice u).card =
          ∑ u ∈ G.neighborFinset v, b u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hspec := Classical.choose_spec
          (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq
        exact (Finset.card_map _).trans hspec.2
      omega
    have hle := G'.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD'dom
    omega
  have hG'_ge : c₀ + ∑ u ∈ G.neighborFinset v, b u ≤ G'.vertexEdgeDominationNumber := by
    obtain ⟨S', hS'dom, hS'card⟩ := G'.exists_isVertexEdgeDominatingSet_card_eq
    let S'₀ : Finset outside := Finset.univ.filter (fun z : outside ↦ (⟨z.1, z.2.1⟩ : U) ∈ S')
    have hS'₀dom : (G.induce outside).IsVertexEdgeDominatingSet (S'₀ : Set outside) := by
      intro x y hadj
      obtain ⟨s, hsS', hdoms⟩ := hS'dom (x := ⟨x.1, x.2.1⟩) (y := ⟨y.1, y.2.1⟩) hadj
      have hsout : s.1 ∈ outside := by
        refine ⟨s.2, fun u hu hu' hr ↦ ?_⟩
        rcases hdoms with hx | hy
        · rcases (G.mem_closedNeighborSet s.1 x.1).mp
            (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
          · exact x.2.2 u hu hu' ((Subtype.ext h.symm : (⟨s.1, s.2⟩ : U) = ⟨x.1, x.2.1⟩) ▸ hr)
          · have hadj' : G'.Adj s ⟨x.1, x.2.1⟩ := h
            exact x.2.2 u hu hu' (hr.trans hadj'.reachable)
        · rcases (G.mem_closedNeighborSet s.1 y.1).mp
            (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
          · exact y.2.2 u hu hu' ((Subtype.ext h.symm : (⟨s.1, s.2⟩ : U) = ⟨y.1, y.2.1⟩) ▸ hr)
          · have hadj' : G'.Adj s ⟨y.1, y.2.1⟩ := h
            exact y.2.2 u hu hu' (hr.trans hadj'.reachable)
      refine ⟨⟨s.1, hsout⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_coe.mp hsS'⟩), ?_⟩
      rcases hdoms with hx | hy
      · exact Or.inl (mem_induce_closedNeighborSet.mpr (mem_deleteVertex_closedNeighborSet.mp hx))
      · exact Or.inr (mem_induce_closedNeighborSet.mpr (mem_deleteVertex_closedNeighborSet.mp hy))
    have hc₀_le : c₀ ≤ S'₀.card :=
      (G.induce outside).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS'₀dom
    let S'u (u : V) : Finset (branch u) :=
      Finset.univ.filter (fun z : branch u ↦ (⟨z.1, z.2.choose_spec.1⟩ : U) ∈ S')
    have hb_le : ∀ u ∈ G.neighborFinset v, b u ≤ (S'u u).card := by
      intro u hu
      refine (G.induce (branch u)).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet ?_
      intro x y hadj
      obtain ⟨s, hsS', hdoms⟩ := hS'dom
        (x := ⟨x.1, x.2.choose_spec.1⟩) (y := ⟨y.1, y.2.choose_spec.1⟩) hadj
      have hsbr : s.1 ∈ branch u := by
        rcases hdoms with hx | hy
        · rcases (G.mem_closedNeighborSet s.1 x.1).mp
            (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
          · exact h ▸ x.2
          · obtain ⟨hu', _, hr⟩ := x.2
            have hadj' : G'.Adj s ⟨x.1, x.2.choose_spec.1⟩ := h
            exact ⟨hu', s.2, hr.trans hadj'.symm.reachable⟩
        · rcases (G.mem_closedNeighborSet s.1 y.1).mp
            (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
          · exact h ▸ y.2
          · obtain ⟨hu', _, hr⟩ := y.2
            have hadj' : G'.Adj s ⟨y.1, y.2.choose_spec.1⟩ := h
            exact ⟨hu', s.2, hr.trans hadj'.symm.reachable⟩
      refine ⟨⟨s.1, hsbr⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_coe.mp hsS'⟩), ?_⟩
      rcases hdoms with hx | hy
      · exact Or.inl (mem_induce_closedNeighborSet.mpr (mem_deleteVertex_closedNeighborSet.mp hx))
      · exact Or.inr (mem_induce_closedNeighborSet.mpr (mem_deleteVertex_closedNeighborSet.mp hy))
    let embU : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S'₀V : Finset V := S'₀.map embOut
    let S'uV (u : V) : Finset V := (S'u u).map ⟨Subtype.val, Subtype.val_injective⟩
    have hdisj_all :
        Disjoint S'₀V ((G.neighborFinset v).biUnion S'uV) ∧
        ((G.neighborFinset v : Set V)).PairwiseDisjoint S'uV := by
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro z hz0 hzu
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz0
        obtain ⟨u, hu, hz⟩ := Finset.mem_biUnion.mp hzu
        obtain ⟨w', _, hww⟩ := Finset.mem_map.mp hz
        dsimp [embOut] at hww
        have hwbr : w.1 ∈ branch u := by rw [← hww]; exact w'.2
        exact w.2.2 u hu hwbr.choose hwbr.choose_spec.choose_spec
      · intro u₁ hu₁ u₂ hu₂ hne
        change Disjoint (S'uV u₁) (S'uV u₂)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨w₁, _, rfl⟩ := Finset.mem_map.mp hz1
        obtain ⟨w₂, _, hw12⟩ := Finset.mem_map.mp hz2
        dsimp at hw12
        have hw1_br2 : w₁.1 ∈ branch u₂ := by rw [← hw12]; exact w₂.2
        exact Set.disjoint_left.mp (hbranch_disj u₁ hu₁ u₂ hu₂ hne) w₁.2 hw1_br2
    have hsub_S' : S'₀V ∪ (G.neighborFinset v).biUnion S'uV ⊆ S'.map embU := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz0 | hzu
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz0
        exact Finset.mem_map.mpr ⟨⟨w.1, w.2.1⟩, (Finset.mem_filter.mp hw).2, rfl⟩
      · obtain ⟨u, _, hz⟩ := Finset.mem_biUnion.mp hzu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        exact Finset.mem_map.mpr ⟨⟨w.1, w.2.choose_spec.1⟩, (Finset.mem_filter.mp hw).2, rfl⟩
    have hcard_le := Finset.card_le_card hsub_S'
    rw [Finset.card_union_of_disjoint hdisj_all.1, Finset.card_biUnion hdisj_all.2,
      Finset.card_map embU, hS'card] at hcard_le
    have hS'₀V : S'₀V.card = S'₀.card := Finset.card_map _
    have hS'uV : ∑ u ∈ G.neighborFinset v, (S'uV u).card =
        ∑ u ∈ G.neighborFinset v, (S'u u).card :=
      Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
    have hsum_le := Finset.sum_le_sum hb_le
    omega
  have hG_le : G.vertexEdgeDominationNumber ≤ 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u := by
    let A_choice : ∀ u ∈ G.neighborFinset v, Finset V := fun u hu ↦
      Classical.choose (ha_spec u hu)
    let D₀ : Finset V :=
      insert v (A₀V ∪ (G.neighborFinset v).biUnion (fun u ↦
        if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅))
    have hD₀dom : G.IsVertexEdgeDominatingSet (D₀ : Set V) := by
      intro x y hadj
      by_cases hxv : x = v
      · subst hxv
        exact ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
          G.vertexEdgeDominates_self_left x y⟩
      · by_cases hyv : y = v
        · subst hyv
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            G.vertexEdgeDominates_self_right x y⟩
        · have hadj' : G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hadj
          by_cases hxout : x ∈ outside
          · have hyout : y ∈ outside := ⟨hyv, fun u hu hu' hr ↦
              hxout.2 u hu hu' (hr.trans hadj'.symm.reachable)⟩
            obtain ⟨s, hsA₀, hdoms⟩ := hA₀dom (x := ⟨x, hxout⟩) (y := ⟨y, hyout⟩) hadj
            refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsA₀, rfl⟩))), ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
            · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
          · obtain ⟨u, hu, hxbr⟩ : ∃ u ∈ G.neighborFinset v, x ∈ branch u := by
              by_contra! hall
              exact hxout ⟨hxv, fun u hu hu' hr ↦ hall u hu ⟨hu', hxv, hr⟩⟩
            have hybr : y ∈ branch u :=
              ⟨hxbr.choose, hyv, hxbr.choose_spec.choose_spec.trans hadj'.reachable⟩
            have hspec := Classical.choose_spec (ha_spec u hu)
            obtain ⟨s, hsins, hdoms⟩ := hspec.2.2
              (x := ⟨x, Or.inr hxbr⟩) (y := ⟨y, Or.inr hybr⟩) hadj
            by_cases hsv : s.1 = v
            · refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (hsv ▸ mem_induce_closedNeighborSet.mp hx)
              · exact Or.inr (hsv ▸ mem_induce_closedNeighborSet.mp hy)
            · have hsAu : s.1 ∈ A_choice u hu := hsins.resolve_left hsv
              have hs_mem : s.1 ∈ (G.neighborFinset v).biUnion (fun u ↦
                  if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅) := by
                refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
                simp only [hu, ↓reduceDIte]
                exact hsAu
              refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ hs_mem)), ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
              · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
    have hD₀card : D₀.card ≤ 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u := by
      have h1 : D₀.card ≤ (A₀V ∪ (G.neighborFinset v).biUnion (fun u ↦
          if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅)).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : (A₀V ∪ (G.neighborFinset v).biUnion (fun u ↦
          if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅)).card ≤
          A₀V.card + ∑ u ∈ G.neighborFinset v,
            (if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      have hA₀V_card : A₀V.card = c₀ := (Finset.card_map _).trans hA₀card
      have hsum_eq : ∑ u ∈ G.neighborFinset v,
          (if hu : u ∈ G.neighborFinset v then A_choice u hu else ∅).card =
          ∑ u ∈ G.neighborFinset v, a u := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        simp only [hu, ↓reduceDIte]
        exact (Classical.choose_spec (ha_spec u hu)).2.1
      omega
    have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD₀dom
    omega
  have hsum_diff : ∑ u ∈ G.neighborFinset v, (b u - a u) = 1 := by
    have h0 : G'.vertexEdgeDominationNumber = G.vertexEdgeDominationNumber := hvzero
    have hsub_sum : ∑ u ∈ G.neighborFinset v, (b u - a u) =
        (∑ u ∈ G.neighborFinset v, b u) - ∑ u ∈ G.neighborFinset v, a u :=
      Finset.sum_tsub_distrib _ fun u hu ↦ (hab_bounds u hu).1
    have htot1 : 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u ≤ c₀ + ∑ u ∈ G.neighborFinset v, b u :=
      hG_ge.trans (h0 ▸ hG'_le)
    have htot2 : 1 + ∑ u ∈ G.neighborFinset v, a u ≤ ∑ u ∈ G.neighborFinset v, b u := by
      have hcomm : c₀ + (1 + ∑ u ∈ G.neighborFinset v, a u) ≤
          c₀ + ∑ u ∈ G.neighborFinset v, b u := by
        calc c₀ + (1 + ∑ u ∈ G.neighborFinset v, a u)
            = 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u := by ac_rfl
          _ ≤ c₀ + ∑ u ∈ G.neighborFinset v, b u := htot1
      exact Nat.add_le_add_iff_left.mp hcomm
    have htot3 : c₀ + ∑ u ∈ G.neighborFinset v, b u ≤ 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u := by
      rw [← h0] at hG_le
      exact hG'_ge.trans hG_le
    have htot4 : ∑ u ∈ G.neighborFinset v, b u ≤ 1 + ∑ u ∈ G.neighborFinset v, a u := by
      have hcomm : c₀ + ∑ u ∈ G.neighborFinset v, b u ≤
          c₀ + (1 + ∑ u ∈ G.neighborFinset v, a u) := by
        calc c₀ + ∑ u ∈ G.neighborFinset v, b u
            ≤ 1 + c₀ + ∑ u ∈ G.neighborFinset v, a u := htot3
          _ = c₀ + (1 + ∑ u ∈ G.neighborFinset v, a u) := by ac_rfl
      exact Nat.add_le_add_iff_left.mp hcomm
    rw [hsub_sum]
    exact Nat.sub_eq_of_eq_add (le_antisymm htot4 htot2)
  have hex_j : ∃ j ∈ G.neighborFinset v, b j = a j + 1 ∧
      ∀ u ∈ G.neighborFinset v, u ≠ j → b u = a u := by
    have hpos_sum : 0 < ∑ u ∈ G.neighborFinset v, (b u - a u) := by omega
    obtain ⟨j, hj, hjpos⟩ := Finset.sum_pos_iff.mp hpos_sum
    have hbj : b j = a j + 1 := by have := hab_bounds j hj; omega
    refine ⟨j, hj, hbj, fun u hu huj ↦ ?_⟩
    have hsplit := Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ b w - a w) hj
    have hu_mem : u ∈ (G.neighborFinset v).erase j := Finset.mem_erase.mpr ⟨huj, hu⟩
    have hle_rest : b u - a u ≤ ∑ w ∈ (G.neighborFinset v).erase j, (b w - a w) :=
      Finset.single_le_sum (f := fun w ↦ b w - a w) (fun _ _ ↦ Nat.zero_le _) hu_mem
    have := hab_bounds u hu
    omega
  obtain ⟨j, hj, hbj, hbu_eq⟩ := hex_j
  obtain ⟨Aj, hAjsub, hAjcard, hAjdom⟩ := ha_spec j hj
  let D : Finset V :=
    A₀V ∪ ((G.neighborFinset v).erase j).biUnion B_choice ∪ insert j Aj
  have hDdom : G.IsVertexEdgeDominatingSet (D : Set V) := by
    intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      refine ⟨j, Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_insert_self _ _)),
        G.vertexEdgeDominates_of_adj_left ((G.mem_neighborFinset x j).mp hj).symm⟩
    · by_cases hyv : y = v
      · subst hyv
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_insert_self _ _)),
          G.vertexEdgeDominates_of_adj_right ((G.mem_neighborFinset y j).mp hj).symm⟩
      · have hadj' : G'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ := hadj
        by_cases hxout : x ∈ outside
        · have hyout : y ∈ outside := ⟨hyv, fun u hu hu' hr ↦
            hxout.2 u hu hu' (hr.trans hadj'.symm.reachable)⟩
          obtain ⟨s, hsA₀, hdoms⟩ := hA₀dom (x := ⟨x, hxout⟩) (y := ⟨y, hyout⟩) hadj
          refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsA₀, rfl⟩))), ?_⟩
          rcases hdoms with hx | hy
          · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
          · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
        · obtain ⟨u, hu, hxbr⟩ : ∃ u ∈ G.neighborFinset v, x ∈ branch u := by
            by_contra! hall
            exact hxout ⟨hxv, fun u hu hu' hr ↦ hall u hu ⟨hu', hxv, hr⟩⟩
          have hybr : y ∈ branch u :=
            ⟨hxbr.choose, hyv, hxbr.choose_spec.choose_spec.trans hadj'.reachable⟩
          by_cases huj : u = j
          · subst huj
            obtain ⟨s, hsins, hdoms⟩ := hAjdom
              (x := ⟨x, Or.inr hxbr⟩) (y := ⟨y, Or.inr hybr⟩) hadj
            by_cases hsv : s.1 = v
            · have hxy_u : x = u ∨ y = u := by
                rcases hdoms with hx | hy
                · rcases (G.mem_closedNeighborSet s.1 x).mp
                    (mem_induce_closedNeighborSet.mp hx) with h | h
                  · exact False.elim (hxv (h.trans hsv))
                  · exact Or.inl (hbranch_adj_unique u hu x hxbr (hsv ▸ h))
                · rcases (G.mem_closedNeighborSet s.1 y).mp
                    (mem_induce_closedNeighborSet.mp hy) with h | h
                  · exact False.elim (hyv (h.trans hsv))
                  · exact Or.inr (hbranch_adj_unique u hu y hybr (hsv ▸ h))
              refine ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_insert_self _ _)), ?_⟩
              rcases hxy_u with hxu | hyu
              · exact Or.inl (hxu ▸ G.self_mem_closedNeighborSet u)
              · exact Or.inr (hyu ▸ G.self_mem_closedNeighborSet u)
            · have hsAj : s.1 ∈ Aj := hsins.resolve_left hsv
              refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_insert_of_mem hsAj)), ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
              · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
          · have hspec := Classical.choose_spec
              (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq
            obtain ⟨s, hsBu, hdoms⟩ := hspec.1 (x := ⟨x, hxbr⟩) (y := ⟨y, hybr⟩) hadj
            have hsB : s.1 ∈ B_choice u :=
              Finset.mem_map.mpr ⟨s, Finset.mem_coe.mp hsBu, rfl⟩
            refine ⟨s.1, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huj, hu⟩, hsB⟩))), ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_induce_closedNeighborSet.mp hx)
            · exact Or.inr (mem_induce_closedNeighborSet.mp hy)
  have hDcard : D.card ≤ G.vertexEdgeDominationNumber := by
    have h1 : D.card ≤ A₀V.card + (((G.neighborFinset v).erase j).biUnion B_choice).card +
        (insert j Aj).card := by
      calc D.card ≤ (A₀V ∪ ((G.neighborFinset v).erase j).biUnion B_choice).card +
            (insert j Aj).card := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hA₀V_card : A₀V.card = c₀ := (Finset.card_map _).trans hA₀card
    have hsum_erase : ∑ u ∈ (G.neighborFinset v).erase j, (B_choice u).card =
        ∑ u ∈ (G.neighborFinset v).erase j, a u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' := (Finset.mem_erase.mp hu).1
      have humem := (Finset.mem_erase.mp hu).2
      have hspec := Classical.choose_spec
        (G.induce (branch u)).exists_isVertexEdgeDominatingSet_card_eq
      rw [Finset.card_map, hspec.2]
      exact hbu_eq u humem hu'
    have hbi_le : (((G.neighborFinset v).erase j).biUnion B_choice).card ≤
        ∑ u ∈ (G.neighborFinset v).erase j, a u :=
      Finset.card_biUnion_le.trans_eq hsum_erase
    have hAj_ins : (insert j Aj).card ≤ Aj.card + 1 := Finset.card_insert_le _ _
    rw [hAjcard] at hAj_ins
    have hsplit := Finset.add_sum_erase (G.neighborFinset v) a hj
    omega
  have hDmin : D ∈ G.minVertexEdgeDominatingSets := by
    rw [G.mem_minVertexEdgeDominatingSets]
    exact ⟨hDdom, le_antisymm hDcard (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
      hDdom)⟩
  have hvD : v ∈ D := hvfix D hDmin
  simp only [D, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_insert] at hvD
  rcases hvD with (hvA₀ | ⟨u, ⟨_, _⟩, hvu⟩) | (hvj | hvAj)
  · obtain ⟨w, _, hwv⟩ := Finset.mem_map.mp hvA₀
    exact w.2.1 hwv
  · obtain ⟨w, _, hwv⟩ := Finset.mem_map.mp hvu
    rcases w.2 with ⟨_, hwv', _⟩
    exact hwv' hwv
  · exact (G.ne_of_adj ((G.mem_neighborFinset v j).mp hj)) hvj
  · rcases hAjsub (Finset.mem_coe.mpr hvAj) with ⟨_, hvv, _⟩
    exact hvv rfl

end FixedVerticesOnCycles

end Papers.arxiv_2610_26912
