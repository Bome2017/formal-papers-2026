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

public import Papers.arxiv_2610_26912.TreesAndCycles

/-!
# Fixed Vertices in Forests and Nonempty Forests in $\mathcal{CVR}_{ve}$

Corollary 2.23 and the Section 3 characterization of nonempty forests in
$\mathcal{CVR}_{ve}$ from Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Fixed vertices in forests**:
  `veFixedVertices_eq_veRemovePlus_of_isAcyclic` (Corollary 2.23: for every forest $F$,
  $V_{\mathrm{fix}}(F) = V^+(F)$).
- **Nonempty forests in $\mathcal{CVR}_{ve}$ (Section 3, `lines 1077–1083`)**:
  `isAcyclic_isVeVertexCritical_iff_forall_component_card_eq_two` and
  `isAcyclic_isVeVertexCritical_iff_forall_component_iso_top_fin_two` (a nonempty forest $F$
  belongs to $\mathcal{CVR}_{ve}$ if and only if each connected component has order 2 / is
  isomorphic to $K_2$).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 2.4 (`lines 1055–1065`): Corollary 2.23.
- Section 3 (`lines 1077–1083`): characterization of nonempty forests in $\mathcal{CVR}_{ve}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

section Forests

variable {V : Type*}

private lemma mem_induce_closedNeighborSet_cc {G : SimpleGraph V} {S : Set V} {u x : S} :
    x ∈ (G.induce S).closedNeighborSet u ↔ x.1 ∈ G.closedNeighborSet u.1 := by
  simp [mem_closedNeighborSet, Subtype.ext_iff]

/-- **Corollary 2.23**: For every forest $F$ (`F.IsAcyclic`),
$V_{\mathrm{fix}}(F) = V^+(F)$. -/
theorem veFixedVertices_eq_veRemovePlus_of_isAcyclic [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    veFixedVertices F = veRemovePlus F := by
  ext v
  refine ⟨fun hvfix ↦ ?_, fun hvplus ↦ veRemovePlus_subset_veFixedVertices F hvplus⟩
  rcases (Set.ext_iff.mp (veRemove_union_eq_univ F) v).mpr (Set.mem_univ v) with
    (hvmin | hvzero) | hvplus
  · exfalso
    have hvfree : v ∈ veFreeVertices F := by
      rw [veRemoveMinus_eq_veFreeMinus] at hvmin
      exact hvmin.1
    exact Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint F).1 hvfix hvfree
  · obtain ⟨c, hc⟩ := exists_isCycle_of_mem_veFixedZero ⟨hvfix, hvzero⟩
    exact False.elim (hF c hc)
  · exact hvplus

/-- **Section 3 (`lines 1077–1083`)**: A finite forest $F$ (`F.IsAcyclic`) belongs to
$\mathcal{CVR}_{ve}$ (i.e. $V(F) = V^-(F)$) if and only if each connected component of $F$ has
order 2. -/
theorem isAcyclic_isVeVertexCritical_iff_forall_component_card_eq_two
    [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    IsVeVertexCritical F ↔ ∀ c : F.ConnectedComponent, Nat.card c.supp = 2 := by
  classical
  rw [isVeVertexCritical_iff_veRemoveZero_eq_empty]
  constructor
  · intro h0 c
    change Nat.card ↥c = 2
    rw [Nat.card_eq_fintype_card]
    have hc_tree : c.toSimpleGraph.IsTree := hF.isTree_connectedComponent c
    have hne_supp : Nonempty ↥c := c.nonempty_supp.to_subtype
    have hc_pos : 1 ≤ Fintype.card ↥c := Fintype.card_pos
    by_cases h1 : Fintype.card ↥c = 1
    · obtain ⟨v, hv⟩ := c.nonempty_supp
      have hiso : F.IsIsolated v := by
        intro w hadj
        have hw_supp : w ∈ c.supp := (ConnectedComponent.eq.mpr hadj.reachable).symm.trans hv
        have hvw : (⟨w, hw_supp⟩ : ↥c) = ⟨v, hv⟩ :=
          (Fintype.card_le_one_iff.mp (by omega : Fintype.card ↥c ≤ 1))
            ⟨w, hw_supp⟩ ⟨v, hv⟩
        have hvw_val : w = v := congrArg Subtype.val hvw
        exact F.loopless.irrefl v (hvw_val ▸ hadj)
      have hv0 : v ∈ veRemoveZero F := isIsolated_mem_veRemoveZero hiso
      rw [h0] at hv0
      exact False.elim (Set.notMem_empty v hv0)
    · by_contra hne2
      have hc_ge3 : 3 ≤ Fintype.card ↥c := by omega
      obtain ⟨w, hw0⟩ := veRemoveZero_nonempty_of_isTree hc_tree hc_ge3
      have hw0_F : w.1 ∈ veRemoveZero F := by
        rw [mem_veRemoveZero]
        have hFsum := F.vertexEdgeDominationNumber_eq_sum_connectedComponents
        have hdel_le : (F.deleteVertex w.1).vertexEdgeDominationNumber ≤
            F.vertexEdgeDominationNumber := by
          obtain ⟨Sw, hSwdom, hSwcard⟩ :=
            (c.toSimpleGraph.deleteVertex w).exists_isVertexEdgeDominatingSet_card_eq
          let S_other : ∀ d : F.ConnectedComponent, Finset ↥d := fun d ↦
            Classical.choose d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq
          let predD : {z : V // z ≠ w.1} → Prop := fun z ↦
            (∃ hz : z.1 ∈ c.supp, (⟨⟨z.1, hz⟩, fun h ↦ z.2 (congrArg Subtype.val h)⟩ :
              {u : ↥c // u ≠ w}) ∈ Sw) ∨
            ∃ d ∈ Finset.univ.erase c, ∃ hz : z.1 ∈ d.supp,
              (⟨z.1, hz⟩ : ↥d) ∈ S_other d
          have : DecidablePred predD := Classical.decPred predD
          let D : Finset {z : V // z ≠ w.1} := Finset.univ.filter predD
          have hDdom : (F.deleteVertex w.1).IsVertexEdgeDominatingSet (D : Set _) := by
            intro x y hadj
            have hadjF : F.Adj x.1 y.1 := hadj
            let d := F.connectedComponentMk x.1
            have hxd : x.1 ∈ d.supp := rfl
            have hyd : y.1 ∈ d.supp := (ConnectedComponent.eq.mpr hadjF.reachable).symm
            by_cases hdc : d = c
            · have hxc : x.1 ∈ c.supp := hdc
              have hyc : y.1 ∈ c.supp := (ConnectedComponent.eq.mpr hadjF.reachable).symm.trans hdc
              obtain ⟨s, hsSw, hdoms⟩ := hSwdom
                (x := ⟨⟨x.1, hxc⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩)
                (y := ⟨⟨y.1, hyc⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩) hadj
              have hpred : predD ⟨s.1.1, fun h ↦ s.2 (Subtype.ext h)⟩ :=
                Or.inl ⟨s.1.2, Finset.mem_coe.mp hsSw⟩
              have hsD : (⟨s.1.1, fun h ↦ s.2 (Subtype.ext h)⟩ : {z : V // z ≠ w.1}) ∈ D :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩
              refine ⟨⟨s.1.1, fun h ↦ s.2 (Subtype.ext h)⟩, Finset.mem_coe.mpr hsD, ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr
                  (mem_induce_closedNeighborSet_cc.mp
                    (mem_deleteVertex_closedNeighborSet.mp hx)))
              · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr
                  (mem_induce_closedNeighborSet_cc.mp
                    (mem_deleteVertex_closedNeighborSet.mp hy)))
            · have hd_mem : d ∈ Finset.univ.erase c :=
                Finset.mem_erase.mpr ⟨hdc, Finset.mem_univ _⟩
              have hspec := Classical.choose_spec
                d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq
              obtain ⟨s, hsSd, hdoms⟩ := hspec.1 (x := ⟨x.1, hxd⟩) (y := ⟨y.1, hyd⟩) hadj
              have hsw : s.1 ≠ w.1 := fun h ↦ hdc
                (s.2.symm.trans ((congrArg F.connectedComponentMk h).trans w.2))
              have hpred : predD ⟨s.1, hsw⟩ :=
                Or.inr ⟨d, hd_mem, s.2, Finset.mem_coe.mp hsSd⟩
              have hsD : (⟨s.1, hsw⟩ : {z : V // z ≠ w.1}) ∈ D :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩
              refine ⟨⟨s.1, hsw⟩, Finset.mem_coe.mpr hsD, ?_⟩
              rcases hdoms with hx | hy
              · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr
                  (mem_induce_closedNeighborSet_cc.mp hx))
              · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr
                  (mem_induce_closedNeighborSet_cc.mp hy))
          have hDcard : D.card ≤
              c.toSimpleGraph.vertexEdgeDominationNumber +
              ∑ d ∈ Finset.univ.erase c, d.toSimpleGraph.vertexEdgeDominationNumber := by
            let embV : {z : V // z ≠ w.1} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
            let SwV : Finset V := Sw.map ⟨fun s ↦ s.1.1, fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext h)⟩
            let OdV : F.ConnectedComponent → Finset V := fun d ↦
              (S_other d).map ⟨Subtype.val, Subtype.val_injective⟩
            have hsub : D.map embV ⊆ SwV ∪ (Finset.univ.erase c).biUnion OdV := by
              intro z hz
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
              rcases (Finset.mem_filter.mp hu).2 with ⟨hz, hsu⟩ | ⟨d, hd, hz, hsd⟩
              · exact Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨⟨⟨u.1, hz⟩, fun h ↦ u.2 (congrArg Subtype.val h)⟩, hsu, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d, hd,
                  Finset.mem_map.mpr ⟨⟨u.1, hz⟩, hsd, rfl⟩⟩)
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_map] at h1
            have h2 : (SwV ∪ (Finset.univ.erase c).biUnion OdV).card ≤
                SwV.card + ∑ d ∈ Finset.univ.erase c, (OdV d).card :=
              (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
            have hSwV : SwV.card = c.toSimpleGraph.vertexEdgeDominationNumber := by
              rw [Finset.card_map, hSwcard]; exact hw0
            have hOd_sum : ∑ d ∈ Finset.univ.erase c, (OdV d).card =
                ∑ d ∈ Finset.univ.erase c, d.toSimpleGraph.vertexEdgeDominationNumber := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [Finset.card_map]
              exact (Classical.choose_spec
                d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq).2
            omega
          have hle :=
            (F.deleteVertex w.1).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun d : F.ConnectedComponent ↦ d.toSimpleGraph.vertexEdgeDominationNumber)
            (Finset.mem_univ c)
          omega
        have hdel_ge : F.vertexEdgeDominationNumber ≤
            (F.deleteVertex w.1).vertexEdgeDominationNumber := by
          obtain ⟨S, hSdom, hScard⟩ := (F.deleteVertex w.1).exists_isVertexEdgeDominatingSet_card_eq
          let Sc : Finset {u : ↥c // u ≠ w} :=
            Finset.univ.filter (fun u : {u : ↥c // u ≠ w} ↦
              (⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩ : {z : V // z ≠ w.1}) ∈ S)
          have hScdom :
              (c.toSimpleGraph.deleteVertex w).IsVertexEdgeDominatingSet (Sc : Set _) := by
            intro x y hadj
            obtain ⟨s, hsS, hdoms⟩ := hSdom
              (x := ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩)
              (y := ⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩) hadj
            have hsc : s.1 ∈ c.supp := by
              rcases hdoms with hx | hy
              · rcases (F.mem_closedNeighborSet s.1 x.1.1).mp
                  (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
                · exact h ▸ x.1.2
                · exact (ConnectedComponent.eq.mpr h.symm.reachable).symm.trans x.1.2
              · rcases (F.mem_closedNeighborSet s.1 y.1.1).mp
                  (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
                · exact h ▸ y.1.2
                · exact (ConnectedComponent.eq.mpr h.symm.reachable).symm.trans y.1.2
            refine ⟨⟨⟨s.1, hsc⟩, fun h ↦ s.2 (congrArg Subtype.val h)⟩,
              Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_coe.mp hsS⟩), ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr
                (mem_induce_closedNeighborSet_cc.mpr (mem_deleteVertex_closedNeighborSet.mp hx)))
            · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr
                (mem_induce_closedNeighborSet_cc.mpr (mem_deleteVertex_closedNeighborSet.mp hy)))
          have hc_le : c.toSimpleGraph.vertexEdgeDominationNumber ≤ Sc.card := by
            rw [← hw0]
            exact SimpleGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hScdom
          let Sd (d : F.ConnectedComponent) : Finset ↥d :=
            Finset.univ.filter (fun u : ↥d ↦
              ∃ hu : u.1 ≠ w.1, (⟨u.1, hu⟩ : {z : V // z ≠ w.1}) ∈ S)
          have hd_le : ∀ d ∈ Finset.univ.erase c,
              d.toSimpleGraph.vertexEdgeDominationNumber ≤ (Sd d).card := by
            intro d hd
            have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
            refine d.toSimpleGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet ?_
            intro x y hadj
            have hxw : x.1 ≠ w.1 := fun h ↦ hdc
              (x.2.symm.trans ((congrArg F.connectedComponentMk h).trans w.2))
            have hyw : y.1 ≠ w.1 := fun h ↦ hdc
              (y.2.symm.trans ((congrArg F.connectedComponentMk h).trans w.2))
            obtain ⟨s, hsS, hdoms⟩ := hSdom (x := ⟨x.1, hxw⟩) (y := ⟨y.1, hyw⟩) hadj
            have hsd : s.1 ∈ d.supp := by
              rcases hdoms with hx | hy
              · rcases (F.mem_closedNeighborSet s.1 x.1).mp
                  (mem_deleteVertex_closedNeighborSet.mp hx) with h | h
                · exact h ▸ x.2
                · exact (ConnectedComponent.eq.mpr h.symm.reachable).symm.trans x.2
              · rcases (F.mem_closedNeighborSet s.1 y.1).mp
                  (mem_deleteVertex_closedNeighborSet.mp hy) with h | h
                · exact h ▸ y.2
                · exact (ConnectedComponent.eq.mpr h.symm.reachable).symm.trans y.2
            refine ⟨⟨s.1, hsd⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, s.2, Finset.mem_coe.mp hsS⟩), ?_⟩
            rcases hdoms with hx | hy
            · exact Or.inl (mem_induce_closedNeighborSet_cc.mpr
                (mem_deleteVertex_closedNeighborSet.mp hx))
            · exact Or.inr (mem_induce_closedNeighborSet_cc.mpr
                (mem_deleteVertex_closedNeighborSet.mp hy))
          let embV : {z : V // z ≠ w.1} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          let ScV : Finset V := Sc.map ⟨fun u ↦ u.1.1, fun u₁ u₂ h ↦ Subtype.ext (Subtype.ext h)⟩
          let SdV : F.ConnectedComponent → Finset V := fun d ↦
            (Sd d).map ⟨Subtype.val, Subtype.val_injective⟩
          have hdisj : Disjoint ScV ((Finset.univ.erase c).biUnion SdV) ∧
              ((Finset.univ.erase c : Set F.ConnectedComponent)).PairwiseDisjoint SdV := by
            refine ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]
              intro z hz1 hz2
              obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz1
              obtain ⟨d, hd, hzd⟩ := Finset.mem_biUnion.mp hz2
              obtain ⟨v', _, hvv⟩ := Finset.mem_map.mp hzd
              have hvv' : v'.1 = u.1.1 := hvv
              exact (Finset.mem_erase.mp hd).1
                (v'.2.symm.trans ((congrArg F.connectedComponentMk hvv').trans u.1.2))
            · intro d₁ hd₁ d₂ hd₂ hne
              change Disjoint (SdV d₁) (SdV d₂)
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hz1
              obtain ⟨u₂, _, hu12⟩ := Finset.mem_map.mp hz2
              have hu12' : u₂.1 = u₁.1 := hu12
              exact hne (u₁.2.symm.trans ((congrArg F.connectedComponentMk hu12'.symm).trans u₂.2))
          have hsub : ScV ∪ (Finset.univ.erase c).biUnion SdV ⊆ S.map embV := by
            intro z hz
            rcases Finset.mem_union.mp hz with hz1 | hz2
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz1
              exact Finset.mem_map.mpr ⟨⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩,
                (Finset.mem_filter.mp hu).2, rfl⟩
            · obtain ⟨d, _, hzd⟩ := Finset.mem_biUnion.mp hz2
              obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hzd
              obtain ⟨huw, hsu⟩ := (Finset.mem_filter.mp hu).2
              exact Finset.mem_map.mpr ⟨⟨u.1, huw⟩, hsu, rfl⟩
          have hcard_le := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj.1, Finset.card_biUnion hdisj.2,
            Finset.card_map, Finset.card_map, hScard] at hcard_le
          have hScV : ScV.card = Sc.card := Finset.card_map _
          have hSdV : ∑ d ∈ Finset.univ.erase c, (SdV d).card =
              ∑ d ∈ Finset.univ.erase c, (Sd d).card :=
            Finset.sum_congr rfl fun d _ ↦ Finset.card_map _
          have hsum_ge := Finset.sum_le_sum hd_le
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun d : F.ConnectedComponent ↦ d.toSimpleGraph.vertexEdgeDominationNumber)
            (Finset.mem_univ c)
          omega
        exact le_antisymm hdel_le hdel_ge
      rw [h0] at hw0_F
      exact False.elim (Set.notMem_empty w.1 hw0_F)
  · intro hall
    ext v
    simp only [Set.mem_empty_iff_false, iff_false, mem_veRemoveZero]
    let c₀ := F.connectedComponentMk v
    have hc₀_card : Fintype.card ↥c₀ = 2 := by
      have hall_c₀ := hall c₀
      change Nat.card ↥c₀ = 2 at hall_c₀
      rw [← Nat.card_eq_fintype_card]; exact hall_c₀
    have hc_one : ∀ c : F.ConnectedComponent, c.toSimpleGraph.vertexEdgeDominationNumber = 1 := by
      intro c
      have hcard : Fintype.card ↥c = 2 := by
        have hc2 := hall c; change Nat.card ↥c = 2 at hc2
        rw [← Nat.card_eq_fintype_card]; exact hc2
      obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (by simpa using hcard :
        (Finset.univ : Finset ↥c).card = 2)
      have hadj : c.toSimpleGraph.Adj x y := by
        obtain ⟨p⟩ := c.connected_toSimpleGraph x y
        cases p with
        | nil => exact False.elim (hxy rfl)
        | @cons _ z _ hxz _ =>
          have hz_mem : z ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ z
          rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hz_mem
          rcases hz_mem with hzx | hzy
          · exact False.elim (F.loopless.irrefl x.1 (hzx ▸ hxz))
          · exact hzy ▸ hxz
      refine le_antisymm ?_ ?_
      · have hS : c.toSimpleGraph.IsVertexEdgeDominatingSet (({x} : Finset ↥c) : Set _) := by
          intro a b hab
          refine ⟨x, Finset.mem_singleton_self x, ?_⟩
          have ha_mem : a ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ a
          rw [huniv, Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with rfl | rfl
          · exact c.toSimpleGraph.vertexEdgeDominates_self_left a b
          · exact c.toSimpleGraph.vertexEdgeDominates_of_adj_left hadj
        exact
          (c.toSimpleGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans_eq
            (Finset.card_singleton x)
      · rw [one_le_vertexEdgeDominationNumber_iff]
        intro hbot; rw [hbot] at hadj; exact hadj
    have hF_card : F.vertexEdgeDominationNumber = Fintype.card F.ConnectedComponent := by
      rw [F.vertexEdgeDominationNumber_eq_sum_connectedComponents]
      simp [hc_one]
    have hdel_le : (F.deleteVertex v).vertexEdgeDominationNumber ≤
        Fintype.card F.ConnectedComponent - 1 := by
      let S_other : ∀ d : F.ConnectedComponent, Finset ↥d := fun d ↦
        Classical.choose d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq
      let predD : {z : V // z ≠ v} → Prop := fun z ↦
        ∃ d ∈ Finset.univ.erase c₀, ∃ hz : z.1 ∈ d.supp,
          (⟨z.1, hz⟩ : ↥d) ∈ S_other d
      have : DecidablePred predD := Classical.decPred predD
      let D : Finset {z : V // z ≠ v} := Finset.univ.filter predD
      have hDdom : (F.deleteVertex v).IsVertexEdgeDominatingSet (D : Set _) := by
        intro x y hadj
        have hadjF : F.Adj x.1 y.1 := hadj
        let d := F.connectedComponentMk x.1
        have hxd : x.1 ∈ d.supp := rfl
        have hyd : y.1 ∈ d.supp := (ConnectedComponent.eq.mpr hadjF.reachable).symm
        have hdc₀ : d ≠ c₀ := by
          intro heq
          obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp
            (by simpa using hc₀_card : (Finset.univ : Finset ↥c₀).card = 2)
          have h_in : ∀ u : ↥c₀, u = a ∨ u = b := by
            intro u
            have hum : u ∈ (Finset.univ : Finset ↥c₀) := Finset.mem_univ u
            rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hum
            exact hum
          have hxv : x.1 ≠ v := x.2
          have hyv : y.1 ≠ v := y.2
          have hxy : x.1 ≠ y.1 := F.ne_of_adj hadj
          let u₁ : ↥c₀ := ⟨v, rfl⟩
          let u₂ : ↥c₀ := ⟨x.1, heq ▸ hxd⟩
          let u₃ : ↥c₀ := ⟨y.1, heq ▸ hyd⟩
          rcases h_in u₁ with h1 | h1 <;> rcases h_in u₂ with h2 | h2 <;>
            rcases h_in u₃ with h3 | h3
          · exact hxv (congrArg Subtype.val (h2.trans h1.symm))
          · exact hxv (congrArg Subtype.val (h2.trans h1.symm))
          · exact hyv (congrArg Subtype.val (h3.trans h1.symm))
          · exact hxy (congrArg (fun u : ↥c₀ ↦ u.1) (h2.trans h3.symm))
          · exact hxy (congrArg (fun u : ↥c₀ ↦ u.1) (h2.trans h3.symm))
          · exact hyv (congrArg Subtype.val (h3.trans h1.symm))
          · exact hxv (congrArg Subtype.val (h2.trans h1.symm))
          · exact hxv (congrArg Subtype.val (h2.trans h1.symm))
        have hd_mem : d ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hdc₀, Finset.mem_univ _⟩
        have hspec := Classical.choose_spec d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq
        obtain ⟨s, hsSd, hdoms⟩ := hspec.1 (x := ⟨x.1, hxd⟩) (y := ⟨y.1, hyd⟩) hadj
        have hsv : s.1 ≠ v := fun h ↦ hdc₀
          (s.2.symm.trans (congrArg F.connectedComponentMk h))
        have hpred : predD ⟨s.1, hsv⟩ := ⟨d, hd_mem, s.2, Finset.mem_coe.mp hsSd⟩
        have hsD : (⟨s.1, hsv⟩ : {z : V // z ≠ v}) ∈ D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩
        refine ⟨⟨s.1, hsv⟩, Finset.mem_coe.mpr hsD, ?_⟩
        rcases hdoms with hx | hy
        · exact Or.inl
            (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet_cc.mp hx))
        · exact Or.inr
            (mem_deleteVertex_closedNeighborSet.mpr (mem_induce_closedNeighborSet_cc.mp hy))
      have hDcard : D.card ≤ Fintype.card F.ConnectedComponent - 1 := by
        let embV : {z : V // z ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let OdV : F.ConnectedComponent → Finset V := fun d ↦
          (S_other d).map ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : D.map embV ⊆ (Finset.univ.erase c₀).biUnion OdV := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
          obtain ⟨d, hd, hzd, hsd⟩ := (Finset.mem_filter.mp hu).2
          exact Finset.mem_biUnion.mpr ⟨d, hd,
            Finset.mem_map.mpr ⟨⟨u.1, hzd⟩, hsd, rfl⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_map] at h1
        have hsum : ∑ d ∈ Finset.univ.erase c₀, (OdV d).card =
            ∑ _d ∈ Finset.univ.erase c₀, 1 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.card_map]
          have hspec := Classical.choose_spec
            d.toSimpleGraph.exists_isVertexEdgeDominatingSet_card_eq
          exact hspec.2.trans (hc_one d)
        have h2 : ((Finset.univ.erase c₀).biUnion OdV).card ≤
            Fintype.card F.ConnectedComponent - 1 := by
          refine Finset.card_biUnion_le.trans ?_
          rw [hsum]
          simp [Finset.card_erase_of_mem (Finset.mem_univ c₀)]
        omega
      have hle :=
        (F.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
      omega
    have hpos_cc : 1 ≤ Fintype.card F.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨c₀⟩
    omega

/-- **Section 3 (`lines 1077–1083`, isomorphism form)**: A finite forest $F$ belongs
to $\mathcal{CVR}_{ve}$ if and only if each connected component of $F$ is isomorphic to $K_2$
(`⊤ : SimpleGraph (Fin 2)`). -/
theorem isAcyclic_isVeVertexCritical_iff_forall_component_iso_top_fin_two
    [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} (hF : F.IsAcyclic) :
    IsVeVertexCritical F ↔
      ∀ c : F.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) := by
  rw [isAcyclic_isVeVertexCritical_iff_forall_component_card_eq_two hF]
  refine forall_congr' fun c ↦ ⟨fun hcard ↦ ?_, fun ⟨iso⟩ ↦ ?_⟩
  · classical
    have hcard' : Fintype.card ↥c = 2 := by
      change Nat.card ↥c = 2 at hcard
      rw [← Nat.card_eq_fintype_card]; exact hcard
    obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp
      (by simpa using hcard' : (Finset.univ : Finset ↥c).card = 2)
    have hadj : c.toSimpleGraph.Adj x y := by
      obtain ⟨p⟩ := c.connected_toSimpleGraph x y
      cases p with
      | nil => exact False.elim (hxy rfl)
      | @cons _ z _ hxz _ =>
        have hz_mem : z ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ z
        rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with hzx | hzy
        · exact False.elim (F.loopless.irrefl x.1 (hzx ▸ hxz))
        · exact hzy ▸ hxz
    refine ⟨
      { toEquiv :=
          { toFun := fun u ↦ if u = x then 0 else 1
            invFun := fun i ↦ if i = 0 then x else y
            left_inv := fun u ↦ by
              have hu_mem : u ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ u
              rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hu_mem
              rcases hu_mem with rfl | rfl
              · simp
              · simp [hxy.symm]
            right_inv := fun i ↦ by fin_cases i <;> simp [hxy.symm] }
        map_rel_iff' := ?_ }⟩
    intro u w
    have hu_mem : u ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ u
    have hw_mem : w ∈ (Finset.univ : Finset ↥c) := Finset.mem_univ w
    rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hu_mem hw_mem
    rcases hu_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl <;>
      simp [hxy.symm, hadj, hadj.symm]
  · change Nat.card ↥c = 2
    exact (Nat.card_congr iso.toEquiv).trans (by simp)

end Forests

end Papers.arxiv_2610_26912
