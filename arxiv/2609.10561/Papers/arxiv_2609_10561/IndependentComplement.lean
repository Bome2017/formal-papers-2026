module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Akbar Ali, "Corrigendum
   to "On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs [J. Math. 2022, (2022)
   \#7783128]"", arXiv:2609.10561 (v1), https://arxiv.org/abs/2609.10561v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2609_10561.Transfer

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Independence Outside the Closed Neighborhood of a Maximum-Degree Vertex

Formalization (under standard Lean axioms) of Claim 1 from Abeer M. Albalahi and Akbar Ali,
*Corrigendum to "On the Maximum Symmetric Division Deg Index of $k$-Cyclic Graphs
[J. Math. 2022, (2022) \#7783128]"* (`arXiv:2609.10561v1`).

## Main declarations

- `Papers.arxiv_2609_10561.isIndepSet_compl_closedNeighborSet_of_isMax_sdd`: if `G` maximizes the
  symmetric division deg index among `k`-cyclic graphs on `V` and `v` has maximum degree in `G`,
  then `V \ N_G[v]` is an independent set (Claim 1).
- `Papers.arxiv_2609_10561.induce_compl_closedNeighborSet_eq_bot_of_isMax_sdd`: equivalent induced
  subgraph formulation (`G.induce (G.closedNeighborSet v)ᶜ = ⊥`).

## Source correspondence

Corresponds to `8bAug26_Corrigendum_Max_SDD.tex`
(`arXiv:2609.10561v1`):
- Lines 73–154 (`Claim 1`): `isIndepSet_compl_closedNeighborSet_of_isMax_sdd`,
  `induce_compl_closedNeighborSet_eq_bot_of_isMax_sdd`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_10561

open SimpleGraph

section Claim1

private lemma reachable_transferEdges_of_notMem_support {V : Type*} {G : SimpleGraph V}
    {v w : V} {S : Set V} (hvS : v ∉ S) {a b : V} (p : G.Walk a b) (hw : w ∉ p.support) :
    (transferEdges G v w S).Reachable a b := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    have hx_ne : x ≠ w := fun h ↦ hw (h ▸ Walk.start_mem_support _)
    have hy_ne : y ≠ w := fun h ↦ hw (Walk.support_cons hxy q ▸ List.mem_cons_of_mem x
      (h ▸ Walk.start_mem_support q))
    have hadj : (transferEdges G v w S).Adj x y := by
      rw [transferEdges_adj_of_notMem hvS]
      refine Or.inl ⟨hxy, ?_⟩
      rintro (⟨h1, _⟩ | ⟨h2, _⟩)
      · exact hx_ne h1
      · exact hy_ne h2
    exact hadj.reachable.trans (ih fun hmem ↦ hw (by simp [hmem]))

private lemma two_le_degree_of_adj_adj_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {y z u : V} (hyz : G.Adj y z) (hyu : G.Adj y u) (hzu : z ≠ u) :
    2 ≤ G.degree y := by
  classical
  have hsub : ({z, u} : Finset V) ⊆ G.neighborFinset y := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({z, u} : Finset V).card = 2 := Finset.card_pair hzu
  rw [← card_neighborFinset_eq_degree]
  calc
    2 = ({z, u} : Finset V).card := hcard.symm
    _ ≤ (G.neighborFinset y).card := by convert Finset.card_le_card hsub

/-- If `G` maximizes the symmetric division deg index among all `k`-cyclic graphs on `V` and `v`
has maximum degree in `G`, then `V \ N_G[v]` is an independent set in `G`. -/
theorem isIndepSet_compl_closedNeighborSet_of_isMax_sdd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsKCyclic H k → H.symmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex)
    {v : V} (hv : G.degree v = G.maxDegree) :
    G.IsIndepSet (G.closedNeighborSet v)ᶜ := by
  classical
  by_contra hind
  rw [isIndepSet_iff, Set.Pairwise] at hind
  push Not at hind
  rcases hind with ⟨a, haU, b, hbU, hab_ne, hab_adj⟩
  let U : Set V := (G.closedNeighborSet v)ᶜ
  let Q : SimpleGraph U := G.induce U
  let C : Q.ConnectedComponent := Q.connectedComponentMk ⟨a, haU⟩
  let Qc : Finset V :=
    Finset.univ.filter fun q : V ↦ ∃ hq : q ∈ U, Q.connectedComponentMk ⟨q, hq⟩ = C
  have haQc : a ∈ Qc := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haU, rfl⟩
  obtain ⟨z, hzQc, hzmax⟩ := Finset.exists_max_image Qc (fun q ↦ G.degree q) ⟨a, haQc⟩
  obtain ⟨hzU, hzC⟩ := (Finset.mem_filter.mp hzQc).2
  have hvz_ne : v ≠ z := fun h ↦ hzU (h ▸ self_mem_closedNeighborSet G v)
  have hnot_adj_vz : ¬ G.Adj v z := fun h ↦
    hzU (neighborSet_subset_closedNeighborSet G v h)
  have hQmax : ∀ x ∈ G.neighborFinset z \ G.closedNeighborFinset v,
      G.degree x ≤ G.degree z := by
    intro x hx
    have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp (Finset.mem_sdiff.mp hx).1
    have hxU : x ∈ U := fun hxcl ↦
      (Finset.mem_sdiff.mp hx).2 ((mem_closedNeighborFinset G v x).mpr hxcl)
    have hxQ : Q.Adj ⟨z, hzU⟩ ⟨x, hxU⟩ := hzx
    have hxC : Q.connectedComponentMk ⟨x, hxU⟩ = C :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hxQ).symm.trans hzC
    exact hzmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, hxC⟩)
  have hz_out_ne : (G.neighborFinset z \ G.closedNeighborFinset v).Nonempty := by
    by_cases hza : z = a
    · refine ⟨b, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z b).mpr (hza ▸ hab_adj), ?_⟩⟩
      intro hcl
      exact hbU ((mem_closedNeighborFinset G v b).mp hcl)
    · have hza' : (⟨z, hzU⟩ : U) ≠ ⟨a, haU⟩ := fun h ↦ hza (congrArg Subtype.val h)
      have hreach : Q.Reachable ⟨z, hzU⟩ ⟨a, haU⟩ := ConnectedComponent.eq.mp hzC
      obtain ⟨w0⟩ := hreach
      obtain ⟨y0, hy0_adj, _, _⟩ := Walk.exists_eq_cons_of_ne hza' w0
      refine ⟨y0.1, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z y0.1).mpr hy0_adj, ?_⟩⟩
      intro hcl
      exact y0.2 ((mem_closedNeighborFinset G v y0.1).mp hcl)
  by_cases hinter : (G.neighborFinset z ∩ G.neighborFinset v).Nonempty
  · obtain ⟨y0, hy0⟩ := hinter
    have hy0z : G.Adj z y0 := (G.mem_neighborFinset z y0).mp (Finset.mem_inter.mp hy0).1
    have hy0v : G.Adj v y0 := (G.mem_neighborFinset v y0).mp (Finset.mem_inter.mp hy0).2
    let S : Finset V := G.neighborFinset z \ G.closedNeighborFinset v
    have hs_pos : 0 < S.card := Finset.card_pos.mpr hz_out_ne
    have hSz : (S : Set V) ⊆ G.neighborSet z := fun x hx ↦
      (G.mem_neighborFinset z x).mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1
    have hSv : Disjoint (S : Set V) (G.closedNeighborSet v) := by
      rw [Set.disjoint_left]
      intro x hx hxcl
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
        ((mem_closedNeighborFinset G v x).mpr hxcl)
    have hvS : v ∉ (S : Set V) := fun h ↦
      Set.disjoint_left.mp hSv h (self_mem_closedNeighborSet G v)
    have hy0_nmem_S : y0 ∉ S := fun h ↦
      (Finset.mem_sdiff.mp h).2 ((mem_closedNeighborFinset G v y0).mpr (Or.inr hy0v))
    have hS_sub : S ⊆ (G.neighborFinset z).erase y0 := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxy ↦ hy0_nmem_S (hxy ▸ hx), ?_⟩
      exact (G.mem_neighborFinset z x).mpr (hSz (Finset.mem_coe.mpr hx))
    have hcard_lt : S.card < G.degree z := by
      have h1 : S.card ≤ ((G.neighborFinset z).erase y0).card := Finset.card_le_card hS_sub
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z y0).mpr hy0z),
        card_neighborFinset_eq_degree] at h1
      have hdz_pos : 0 < G.degree z := hy0z.degree_pos_left
      omega
    let G' := transferEdges G v z (S : Set V)
    have hreach : G'.Reachable v z := by
      have hadj_vy0 : G'.Adj v y0 := by
        dsimp only [G']
        rw [transferEdges_adj_of_notMem hvS]
        refine Or.inl ⟨hy0v, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, hvS'⟩)
        · exact hvz_ne h1
        · exact hvS hvS'
      have hadj_y0z : G'.Adj y0 z := by
        dsimp only [G']
        rw [transferEdges_adj_of_notMem hvS]
        refine Or.inl ⟨hy0z.symm, ?_⟩
        rintro (⟨_, hzS⟩ | ⟨_, hy0S⟩)
        · exact G.loopless.irrefl z (hSz hzS)
        · exact hy0_nmem_S hy0S
      exact hadj_vy0.reachable.trans hadj_y0z.reachable
    have hG' : IsKCyclic G' k := by
      refine ⟨connected_transferEdges hG.1 hvS hreach, ?_⟩
      rw [card_edgeFinset_transferEdges hvz_ne hSz hSv, hG.2]
    have hdiff_lt : G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex < 0 := by
      rw [sdd_sub_transferEdges_eq G hvz_ne hSz hSv]
      simp only [hnot_adj_vz, ↓reduceIte]
      have hdz_le_dv : G.degree z ≤ G.degree v := hv ▸ G.degree_le_maxDegree z
      have hterm1 : ∑ u ∈ G.neighborFinset v \ G.closedNeighborFinset z,
          (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree u : ℝ)) ≤ 0 := by
        refine Finset.sum_nonpos fun u hu ↦ ?_
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp hu).1
        have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr hvu.degree_pos_right
        have hdu_le : (G.degree u : ℝ) ≤ G.degree v := by
          exact_mod_cast hv ▸ G.degree_le_maxDegree u
        have hlt : (G.degree v : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
          push_cast
          linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
        exact sub_nonpos.mpr (sddWeight_lt_sddWeight_of_le_lt hdu_pos hdu_le hlt).le
      have hinter_vw : (G.neighborFinset v ∩ G.neighborFinset z).Nonempty :=
        ⟨y0, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y0).mpr hy0v,
          (G.mem_neighborFinset z y0).mpr hy0z⟩⟩
      have hterm2 : ∑ y ∈ G.neighborFinset v ∩ G.neighborFinset z,
          (sddWeight (G.degree v : ℝ) (G.degree y : ℝ) +
            sddWeight (G.degree z : ℝ) (G.degree y : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree y : ℝ) -
            sddWeight ((G.degree z - S.card : ℕ) : ℝ) (G.degree y : ℝ)) < 0 := by
        refine Finset.sum_neg (fun y hy ↦ ?_) hinter_vw
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp hy).1
        have hdy_pos : (0 : ℝ) < G.degree y := Nat.cast_pos.mpr hvy.degree_pos_right
        have hsc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hs_pos
        have hsc_lt : (S.card : ℝ) < G.degree z := Nat.cast_lt.mpr hcard_lt
        have hdz_le : (G.degree z : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdz_le_dv
        have hcast_add : ((G.degree v + S.card : ℕ) : ℝ) = (G.degree v : ℝ) + S.card := by
          push_cast; rfl
        have hcast_sub : ((G.degree z - S.card : ℕ) : ℝ) = (G.degree z : ℝ) - S.card := by
          rw [Nat.cast_sub hcard_lt.le]
        rw [hcast_add, hcast_sub]
        exact sddWeight_pair_sub_lt_zero hdy_pos hsc_pos hsc_lt hdz_le
      have hterm3 : ∑ x ∈ S,
          (sddWeight (G.degree z : ℝ) (G.degree x : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ)) ≤ 0 := by
        refine Finset.sum_nonpos fun x hx ↦ ?_
        have hzx : G.Adj z x := hSz (Finset.mem_coe.mpr hx)
        have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr hzx.degree_pos_right
        have hdx_le : (G.degree x : ℝ) ≤ G.degree z := Nat.cast_le.mpr (hQmax x hx)
        have hlt : (G.degree z : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
          push_cast
          have h1 : (G.degree z : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdz_le_dv
          linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
        exact sub_nonpos.mpr (sddWeight_lt_sddWeight_of_le_lt hdx_pos hdx_le hlt).le
      have hrem_empty : (G.neighborFinset z \ G.closedNeighborFinset v) \ S = ∅ := sdiff_self
      rw [hrem_empty, Finset.sum_empty]
      linarith
    have hle := hmax G' hG'
    linarith
  · have hdisj_zv : Disjoint (G.neighborFinset z) (G.neighborFinset v) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hinter
    obtain ⟨p0⟩ := hG.1 z v
    let p := p0.toPath
    have hp_path : p.1.IsPath := p.2
    obtain ⟨y, hzy, q, hp_eq⟩ := Walk.exists_eq_cons_of_ne hvz_ne.symm p.1
    have hyv_ne : y ≠ v := fun hy ↦ hnot_adj_vz (hy ▸ hzy).symm
    obtain ⟨u, hyu, r, hq_eq⟩ := Walk.exists_eq_cons_of_ne hyv_ne q
    have hp_cons : (Walk.cons hzy q).IsPath := hp_eq ▸ hp_path
    rw [Walk.cons_isPath_iff] at hp_cons
    have hz_nmem_q : z ∉ q.support := hp_cons.2
    have hzu_ne : z ≠ u := by
      intro hzu
      apply hz_nmem_q
      rw [hq_eq, hzu]
      simp [Walk.start_mem_support]
    have hdy_ge : 2 ≤ G.degree y := two_le_degree_of_adj_adj_ne hzy.symm hyu hzu_ne
    have hy_not_v : ¬ G.Adj v y := fun hvy ↦
      Finset.disjoint_left.mp hdisj_zv ((G.mem_neighborFinset z y).mpr hzy)
        ((G.mem_neighborFinset v y).mpr hvy)
    have hy_out : y ∈ G.neighborFinset z \ G.closedNeighborFinset v := by
      refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z y).mpr hzy, ?_⟩
      rw [mem_closedNeighborFinset, not_or]
      exact ⟨hyv_ne, hy_not_v⟩
    have hdy_le_dz : G.degree y ≤ G.degree z := hQmax y hy_out
    have hdz_ge : 2 ≤ G.degree z := hdy_ge.trans hdy_le_dz
    let S : Finset V := (G.neighborFinset z).erase y
    have hy_mem_z : y ∈ G.neighborFinset z := (G.mem_neighborFinset z y).mpr hzy
    have hS_card : S.card = G.degree z - 1 := by
      rw [Finset.card_erase_of_mem hy_mem_z, card_neighborFinset_eq_degree]
    have hs_pos : 0 < S.card := by omega
    have hSz : (S : Set V) ⊆ G.neighborSet z := fun x hx ↦
      (G.mem_neighborFinset z x).mp (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).2
    have hSv : Disjoint (S : Set V) (G.closedNeighborSet v) := by
      rw [Set.disjoint_left]
      intro x hx hxcl
      have hxz : x ∈ G.neighborFinset z := (G.mem_neighborFinset z x).mpr (hSz hx)
      rw [mem_closedNeighborSet] at hxcl
      rcases hxcl with hxv | hvx
      · exact hnot_adj_vz ((G.mem_neighborFinset z v).mp (hxv ▸ hxz)).symm
      · exact Finset.disjoint_left.mp hdisj_zv hxz ((G.mem_neighborFinset v x).mpr hvx)
    have hvS : v ∉ (S : Set V) := fun h ↦
      Set.disjoint_left.mp hSv h (self_mem_closedNeighborSet G v)
    let G' := transferEdges G v z (S : Set V)
    have hy_nmem_S : y ∉ S := Finset.notMem_erase y _
    have hreach_yv : G'.Reachable y v :=
      reachable_transferEdges_of_notMem_support hvS q hz_nmem_q
    have hadj_zy' : G'.Adj z y := by
      dsimp only [G']
      rw [transferEdges_adj_of_notMem hvS]
      refine Or.inl ⟨hzy, ?_⟩
      rintro (⟨_, hyS⟩ | ⟨hyz, _⟩)
      · exact hy_nmem_S hyS
      · exact hzy.ne hyz.symm
    have hreach : G'.Reachable v z := hreach_yv.symm.trans hadj_zy'.reachable.symm
    have hG' : IsKCyclic G' k := by
      refine ⟨connected_transferEdges hG.1 hvS hreach, ?_⟩
      rw [card_edgeFinset_transferEdges hvz_ne hSz hSv, hG.2]
    have hdiff_lt : G.symmetricDivisionDegIndex - G'.symmetricDivisionDegIndex < 0 := by
      rw [sdd_sub_transferEdges_eq G hvz_ne hSz hSv]
      simp only [hnot_adj_vz, ↓reduceIte]
      have hdz_le_dv : G.degree z ≤ G.degree v := hv ▸ G.degree_le_maxDegree z
      have hterm1 : ∑ u ∈ G.neighborFinset v \ G.closedNeighborFinset z,
          (sddWeight (G.degree v : ℝ) (G.degree u : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree u : ℝ)) ≤ 0 := by
        refine Finset.sum_nonpos fun u hu ↦ ?_
        have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_sdiff.mp hu).1
        have hdu_pos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr hvu.degree_pos_right
        have hdu_le : (G.degree u : ℝ) ≤ G.degree v := by
          exact_mod_cast hv ▸ G.degree_le_maxDegree u
        have hlt : (G.degree v : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
          push_cast
          linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
        exact sub_nonpos.mpr (sddWeight_lt_sddWeight_of_le_lt hdu_pos hdu_le hlt).le
      have hinter_empty : G.neighborFinset v ∩ G.neighborFinset z = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp fun ⟨x, hx⟩ ↦
          hinter ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
            (Finset.mem_inter.mp hx).1⟩⟩
      have hterm2 : ∑ y' ∈ G.neighborFinset v ∩ G.neighborFinset z,
          (sddWeight (G.degree v : ℝ) (G.degree y' : ℝ) +
            sddWeight (G.degree z : ℝ) (G.degree y' : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree y' : ℝ) -
            sddWeight ((G.degree z - S.card : ℕ) : ℝ) (G.degree y' : ℝ)) = 0 := by
        rw [hinter_empty, Finset.sum_empty]
      have hterm3 : ∑ x ∈ S,
          (sddWeight (G.degree z : ℝ) (G.degree x : ℝ) -
            sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ)) ≤
          ((G.degree z : ℝ) - 1) *
            (sddWeight (G.degree z : ℝ) (G.degree z : ℝ) -
              sddWeight (2 * (G.degree z : ℝ) - 1) (G.degree z : ℝ)) := by
        have hle_each : ∀ x ∈ S,
            sddWeight (G.degree z : ℝ) (G.degree x : ℝ) -
              sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ) ≤
            sddWeight (G.degree z : ℝ) (G.degree z : ℝ) -
              sddWeight (2 * (G.degree z : ℝ) - 1) (G.degree z : ℝ) := by
          intro x hx
          have hzx : G.Adj z x := hSz (Finset.mem_coe.mpr hx)
          have hx_out : x ∈ G.neighborFinset z \ G.closedNeighborFinset v := by
            refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset z x).mpr hzx, ?_⟩
            intro hcl
            exact Set.disjoint_left.mp hSv (Finset.mem_coe.mpr hx)
              ((mem_closedNeighborFinset G v x).mp hcl)
          have hdx_pos : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr hzx.degree_pos_right
          have hdx_le : (G.degree x : ℝ) ≤ G.degree z := Nat.cast_le.mpr (hQmax x hx_out)
          have hdz_pos : (0 : ℝ) < G.degree z := by
            exact_mod_cast (by omega : 0 < G.degree z)
          have hdz_lt_dvS : (G.degree z : ℝ) < ((G.degree v + S.card : ℕ) : ℝ) := by
            push_cast
            have h1 : (G.degree z : ℝ) ≤ G.degree v := Nat.cast_le.mpr hdz_le_dv
            linarith [show (0 : ℝ) < S.card from Nat.cast_pos.mpr hs_pos]
          have h1 := sddWeight_sub_le_of_le_right hdz_pos hdz_lt_dvS hdx_pos hdx_le
          have h2m_le : 2 * (G.degree z : ℝ) - 1 ≤ ((G.degree v + S.card : ℕ) : ℝ) := by
            rw [hS_card]
            have : G.degree z ≤ G.degree v := hdz_le_dv
            have : (2 * G.degree z - 1 : ℕ) ≤ G.degree v + (G.degree z - 1) := by omega
            have hcast : ((2 * G.degree z - 1 : ℕ) : ℝ) = 2 * (G.degree z : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]
              push_cast
              ring
            rw [← hcast]
            exact_mod_cast this
          have hdz_le_2m : (G.degree z : ℝ) ≤ 2 * (G.degree z : ℝ) - 1 := by
            have : (2 : ℝ) ≤ G.degree z := by exact_mod_cast hdz_ge
            linarith
          have h2 := sddWeight_le_sddWeight_of_le_le hdz_pos hdz_le_2m h2m_le
          linarith
        calc
          ∑ x ∈ S,
              (sddWeight (G.degree z : ℝ) (G.degree x : ℝ) -
                sddWeight ((G.degree v + S.card : ℕ) : ℝ) (G.degree x : ℝ))
            ≤ ∑ _x ∈ S,
                (sddWeight (G.degree z : ℝ) (G.degree z : ℝ) -
                  sddWeight (2 * (G.degree z : ℝ) - 1) (G.degree z : ℝ)) :=
              Finset.sum_le_sum hle_each
          _ = (S.card : ℝ) *
                (sddWeight (G.degree z : ℝ) (G.degree z : ℝ) -
                  sddWeight (2 * (G.degree z : ℝ) - 1) (G.degree z : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((G.degree z : ℝ) - 1) *
                (sddWeight (G.degree z : ℝ) (G.degree z : ℝ) -
                  sddWeight (2 * (G.degree z : ℝ) - 1) (G.degree z : ℝ)) := by
              rw [hS_card, Nat.cast_sub (by omega)]
              push_cast
              ring
      have hrem_eq : (G.neighborFinset z \ G.closedNeighborFinset v) \ S = {y} := by
        ext x
        rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hxz, _⟩, hxS⟩
          by_contra hxy
          exact hxS (Finset.mem_erase.mpr ⟨hxy, hxz⟩)
        · rintro rfl
          exact ⟨Finset.mem_sdiff.mp hy_out, hy_nmem_S⟩
      have hterm4 : ∑ r ∈ (G.neighborFinset z \ G.closedNeighborFinset v) \ S,
          (sddWeight (G.degree z : ℝ) (G.degree r : ℝ) -
            sddWeight ((G.degree z - S.card : ℕ) : ℝ) (G.degree r : ℝ)) ≤
          sddWeight (G.degree z : ℝ) 2 - sddWeight 1 2 := by
        rw [hrem_eq, Finset.sum_singleton, hS_card]
        have hsub1 : G.degree z - (G.degree z - 1) = 1 := by omega
        rw [hsub1]
        push_cast
        have h1_lt : (1 : ℝ) < G.degree z := by exact_mod_cast (by omega : 1 < G.degree z)
        have h2_le : (2 : ℝ) ≤ G.degree y := by exact_mod_cast hdy_ge
        exact sddWeight_sub_one_le_of_le_right h1_lt (by norm_num) h2_le
      have hbound := case_two_sdd_bound_lt_zero (by exact_mod_cast hdz_ge : (2 : ℝ) ≤ G.degree z)
      linarith
    have hle := hmax G' hG'
    linarith

/-- If `G` maximizes the symmetric division deg index among all `k`-cyclic graphs on `V` and `v`
has maximum degree in `G`, then the subgraph induced by `V \ N_G[v]` has no edges. -/
theorem induce_compl_closedNeighborSet_eq_bot_of_isMax_sdd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsKCyclic G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      IsKCyclic H k → H.symmetricDivisionDegIndex ≤ G.symmetricDivisionDegIndex)
    {v : V} (hv : G.degree v = G.maxDegree) :
    G.induce (G.closedNeighborSet v)ᶜ = ⊥ := by
  have hind := isIndepSet_compl_closedNeighborSet_of_isMax_sdd hG hmax hv
  rw [isIndepSet_iff] at hind
  ext x y
  simp only [induce_adj, bot_adj, iff_false]
  intro hadj
  exact hind x.2 y.2 (fun h ↦ G.loopless.irrefl x.1 (h ▸ hadj)) hadj

end Claim1

end Papers.arxiv_2609_10561
