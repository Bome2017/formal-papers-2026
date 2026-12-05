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

public import Papers.arxiv_2610_26912.MinusAndPlus
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Forbidden Subgraphs for Private Edges and Distance Between $V^+(G)$ and $V^-(G)$

Section 2.2 (from Lemma 2.11 through Corollary 2.14 and Figure 1) from Minhui Li, Shumin Zhang,
and Fengming Dong, *Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Induced $2K_2$ and $C_5$**: `HasInducedTwoK2`, `HasCycleFive`,
  `hasInducedTwoK2_or_hasCycleFive_of_two_le_vertexEdgeDominationNumber`
  (Lemma 2.11), `twoK2ApexGraph`, `twoK2ApexGraph_counterexample_converse`.
- **Private-edge subgraph structure for $V^+(G)$**: `privateEdgeRemainderVertices`,
  `hasInducedTwoK2_or_hasCycleFive_privateEdges_induce` (Theorem 2.12).
- **Distance and neighborhood separation**:
  `two_le_edist_of_mem_veRemovePlus_of_mem_veRemoveMinus` (Theorem 2.13),
  `fig1aGraph`, `fig1aGraph_sharpness` (Figure 1(a)),
  `neighborSet_subset_veRemovePlus_union_veRemoveZero` (Corollary 2.14),
  `fig1bGraph`, `fig1bGraph_adjacent_veRemovePlus` (Figure 1(b)).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 2.2 (`lines 543–667`): Lemma 2.11, Theorem 2.12,
  Theorem 2.13, Figure 1, Corollary 2.14.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

/-! ### 1. Induced $2K_2$ or $C_5$ When $\gamma_{ve}(G) \ge 2$ (Lemma 2.11 and Theorem 2.12) -/

section ForbiddenSubgraphs

variable {V : Type*}

/-- A graph `G` contains an **induced copy of $2K_2$** if there exist four distinct vertices
$x_1, y_1, x_2, y_2$ such that $x_1 y_1, x_2 y_2 \in E(G)$ and no other pairs among
$\{x_1, y_1, x_2, y_2\}$ are adjacent. -/
def HasInducedTwoK2 (G : SimpleGraph V) : Prop :=
  ∃ x₁ y₁ x₂ y₂ : V,
    x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
    G.Adj x₁ y₁ ∧ G.Adj x₂ y₂ ∧
    ¬ G.Adj x₁ x₂ ∧ ¬ G.Adj x₁ y₂ ∧ ¬ G.Adj y₁ x₂ ∧ ¬ G.Adj y₁ y₂

/-- A graph `G` contains a **copy of $C_5$** if there exist five distinct vertices
$v_0, v_1, v_2, v_3, v_4$ forming a cycle $v_0 - v_1 - v_2 - v_3 - v_4 - v_0$. -/
def HasCycleFive (G : SimpleGraph V) : Prop :=
  ∃ v₀ v₁ v₂ v₃ v₄ : V,
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₀ ≠ v₄ ∧
    v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧
    v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
    G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₄ ∧ G.Adj v₄ v₀

/-- **Lemma 2.11**: Let $G$ be a finite simple graph. If
$\gamma_{ve}(G) \ge 2$, then $G$ contains either an induced copy of $2K_2$ or a copy of $C_5$. -/
theorem hasInducedTwoK2_or_hasCycleFive_of_two_le_vertexEdgeDominationNumber
    [Fintype V] {G : SimpleGraph V} (hge : 2 ≤ G.vertexEdgeDominationNumber) :
    HasInducedTwoK2 G ∨ HasCycleFive G := by
  classical
  by_contra! hneither
  obtain ⟨hno2k2, hnoc5⟩ := hneither
  have hneV : Nonempty V := by
    by_contra! hemp
    have h0 : G.vertexEdgeDominationNumber = 0 :=
      (G.vertexEdgeDominationNumber_eq_zero_iff).mpr (Subsingleton.elim _ _)
    omega
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u)
    ⟨Classical.arbitrary V, Finset.mem_univ _⟩
  have hv_not_vedom : ¬ G.IsVertexEdgeDominatingSet (({v} : Finset V) : Set V) := by
    intro hdom
    have hle := (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom).trans_eq
      (Finset.card_singleton v)
    omega
  simp only [isVertexEdgeDominatingSet_iff, Finset.coe_singleton, Set.mem_singleton_iff,
    exists_eq_left, not_forall] at hv_not_vedom
  obtain ⟨x, y, hadjxy, hnotdom⟩ := hv_not_vedom
  have hxv : x ≠ v := fun h ↦ hnotdom (G.vertexEdgeDominates_self_left v y |> fun h0 ↦ h ▸ h0)
  have hyv : y ≠ v := fun h ↦ hnotdom (G.vertexEdgeDominates_self_right x v |> fun h0 ↦ h ▸ h0)
  have hnadj_vx : ¬ G.Adj v x := fun h ↦ hnotdom (G.vertexEdgeDominates_of_adj_left h)
  have hnadj_vy : ¬ G.Adj v y := fun h ↦ hnotdom (G.vertexEdgeDominates_of_adj_right h)
  have hnb_or : ∀ u ∈ G.neighborFinset v, G.Adj u x ∨ G.Adj u y := by
    intro u hu
    have hadjvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    by_contra! hno
    apply hno2k2
    refine ⟨v, u, x, y, hxv.symm, hyv.symm, ?_, ?_, hadjvu, hadjxy,
      hnadj_vx, hnadj_vy, hno.1, hno.2⟩
    · intro h; exact hnadj_vx (h ▸ hadjvu)
    · intro h; exact hnadj_vy (h ▸ hadjvu)
  let A : Finset V := G.neighborFinset v ∩ G.neighborFinset x
  let B : Finset V := G.neighborFinset v ∩ G.neighborFinset y
  have hAB : ∀ u ∈ G.neighborFinset v, u ∈ A ∨ u ∈ B := by
    intro u hu
    rcases hnb_or u hu with hux | huy
    · exact Or.inl (Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset x u).mpr hux.symm⟩)
    · exact Or.inr (Finset.mem_inter.mpr ⟨hu, (G.mem_neighborFinset y u).mpr huy.symm⟩)
  have hsub : A ⊆ B ∨ B ⊆ A := by
    by_contra! hnot_sub
    obtain ⟨hAB', hBA'⟩ := hnot_sub
    obtain ⟨u, huA, huB⟩ := Finset.not_subset.mp hAB'
    obtain ⟨z, hzB, hzA⟩ := Finset.not_subset.mp hBA'
    have huv : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_inter.mp huA).1
    have hux : G.Adj x u := (G.mem_neighborFinset x u).mp (Finset.mem_inter.mp huA).2
    have hzv : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hzB).1
    have hzy : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hzB).2
    have hnuy : ¬ G.Adj y u := fun h ↦ huB (Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp huA).1, (G.mem_neighborFinset y u).mpr h⟩)
    have hnzx : ¬ G.Adj x z := fun h ↦ hzA (Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hzB).1, (G.mem_neighborFinset x z).mpr h⟩)
    have huv_ne : v ≠ u := G.ne_of_adj huv
    have hzv_ne : v ≠ z := G.ne_of_adj hzv
    have hxy_ne : x ≠ y := G.ne_of_adj hadjxy
    have hux_ne : u ≠ x := G.ne_of_adj hux.symm
    have hzy_ne : z ≠ y := G.ne_of_adj hzy.symm
    have huz_ne : u ≠ z := fun h ↦ huB (h ▸ hzB)
    have huy_ne : u ≠ y := fun h ↦ hnotdom (G.vertexEdgeDominates_of_adj_right (h ▸ huv))
    have hzx_ne : z ≠ x := fun h ↦ hnotdom (G.vertexEdgeDominates_of_adj_left (h ▸ hzv))
    exact hnoc5 ⟨v, u, x, y, z, huv_ne, hxv.symm, hyv.symm, hzv_ne,
      hux_ne, huy_ne, huz_ne, hxy_ne, hzx_ne.symm, hzy_ne.symm,
      huv, hux.symm, hadjxy, hzy, hzv.symm⟩
  rcases hsub with hAsubB | hBsubA
  · have hB_eq : B = G.neighborFinset v := by
      ext u
      refine ⟨fun hu ↦ (Finset.mem_inter.mp hu).1, fun hu ↦ ?_⟩
      rcases hAB u hu with huA | huB
      · exact hAsubB huA
      · exact huB
    have hsub_y : insert x (G.neighborFinset v) ⊆ G.neighborFinset y := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw_eq | hwv
      · rw [hw_eq]; exact (G.mem_neighborFinset y x).mpr hadjxy.symm
      · rw [← hB_eq] at hwv
        exact (Finset.mem_inter.mp hwv).2
    have hx_not_nb : x ∉ G.neighborFinset v := fun h ↦
      hnadj_vx ((G.mem_neighborFinset v x).mp h)
    have hcard_le : (G.neighborFinset v).card + 1 ≤ (G.neighborFinset y).card := by
      rw [← Finset.card_insert_of_notMem hx_not_nb]
      exact Finset.card_le_card hsub_y
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard_le
    have hy_le := hvmax y (Finset.mem_univ y)
    omega
  · have hA_eq : A = G.neighborFinset v := by
      ext u
      refine ⟨fun hu ↦ (Finset.mem_inter.mp hu).1, fun hu ↦ ?_⟩
      rcases hAB u hu with huA | huB
      · exact huA
      · exact hBsubA huB
    have hsub_x : insert y (G.neighborFinset v) ⊆ G.neighborFinset x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with hw_eq | hwv
      · rw [hw_eq]; exact (G.mem_neighborFinset x y).mpr hadjxy
      · rw [← hA_eq] at hwv
        exact (Finset.mem_inter.mp hwv).2
    have hy_not_nb : y ∉ G.neighborFinset v := fun h ↦
      hnadj_vy ((G.mem_neighborFinset v y).mp h)
    have hcard_le : (G.neighborFinset v).card + 1 ≤ (G.neighborFinset x).card := by
      rw [← Finset.card_insert_of_notMem hy_not_nb]
      exact Finset.card_le_card hsub_x
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard_le
    have hx_le := hvmax x (Finset.mem_univ x)
    omega

/-- Counterexample to the converse of Lemma 2.11 (`lines 585–588`): $2K_2$ with a universal apex
vertex (`0` adjacent to `1, 2, 3, 4`, and edges `1–2`, `3–4`) contains an induced $2K_2$ yet has
$\gamma_{ve}(G) = 1$. -/
def twoK2ApexGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  symm.symm := by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
  loopless.irrefl := by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h2 h1
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2

/-- Decidability of adjacency in `twoK2ApexGraph`. -/
local instance instDecidableRelTwoK2Apex : DecidableRel twoK2ApexGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- Verification of the counterexample to the converse of Lemma 2.11: `twoK2ApexGraph` has an
induced $2K_2$ on `{1, 2, 3, 4}` and $\gamma_{ve}(\mathrm{twoK2ApexGraph}) = 1$. -/
theorem twoK2ApexGraph_counterexample_converse :
    HasInducedTwoK2 twoK2ApexGraph ∧ twoK2ApexGraph.vertexEdgeDominationNumber = 1 := by
  refine ⟨⟨1, 2, 3, 4, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · have hS : twoK2ApexGraph.IsVertexEdgeDominatingSet (({0} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro x y hadj
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; exact twoK2ApexGraph.vertexEdgeDominates_self_left 0 y
      · exact twoK2ApexGraph.vertexEdgeDominates_of_adj_left (Or.inl ⟨rfl, hx0⟩)
    exact (twoK2ApexGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans_eq
      (Finset.card_singleton 0)
  · rw [one_le_vertexEdgeDominationNumber_iff]
    intro hbot
    have hadj : twoK2ApexGraph.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
    rw [hbot] at hadj
    exact hadj

/-- The vertex set $U = V(G[pe_G[v, S]]) \setminus \{v\}$ of endpoints other than `v` of private
edges of `v` with respect to `S`. -/
def privateEdgeRemainderVertices (G : SimpleGraph V) (v : V) (S : Set V) : Set V :=
  {x : V | x ≠ v ∧ ∃ e ∈ vePrivateEdges G v S, x ∈ e}

/-- **Theorem 2.12**: Let $G$ be a graph and $v \in V^+(G)$. For any
$\gamma_{ve}(G)$-set $S$, let $U = V(G[pe_G[v, S]]) \setminus \{v\}$. Then the induced subgraph
$G[U]$ contains either an induced copy of $2K_2$ or a copy of $C_5$. -/
theorem hasInducedTwoK2_or_hasCycleFive_privateEdges_induce
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} (hv : v ∈ veRemovePlus G)
    {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets) :
    HasInducedTwoK2 (G.induce (privateEdgeRemainderVertices G v (S : Set V))) ∨
      HasCycleFive (G.induce (privateEdgeRemainderVertices G v (S : Set V))) := by
  classical
  let U := privateEdgeRemainderVertices G v (S : Set V)
  have hvS : v ∈ S := veRemovePlus_subset_veFixedVertices G hv S hS
  obtain ⟨hSdom, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hgt : G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber := hv
  have hge2 : 2 ≤ (G.induce U).vertexEdgeDominationNumber := by
    by_contra! hlt2
    rcases Nat.eq_zero_or_pos (G.induce U).vertexEdgeDominationNumber with hval | hpos
    · have hbot : G.induce U = ⊥ :=
        (G.induce U).vertexEdgeDominationNumber_eq_zero_iff.mp hval
      have hD : (G.deleteVertex v).IsVertexEdgeDominatingSet
          ((restrictFinsetToDeleteVertex v S : Finset {w : V // w ≠ v}) :
            Set {w : V // w ≠ v}) := by
        intro x y hadj
        obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
        by_cases hwv : w = v
        · subst hwv
          by_cases hpe : s(x.1, y.1) ∈ vePrivateEdges G w (S : Set V)
          · exfalso
            have hxU : x.1 ∈ U := ⟨x.2, s(x.1, y.1), hpe, Sym2.mem_mk_left x.1 y.1⟩
            have hyU : y.1 ∈ U := ⟨y.2, s(x.1, y.1), hpe, Sym2.mem_mk_right x.1 y.1⟩
            have hadjU : (G.induce U).Adj ⟨x.1, hxU⟩ ⟨y.1, hyU⟩ := hadj
            rw [hbot] at hadjU
            exact hadjU
          · rw [mk_mem_vePrivateEdges_iff] at hpe
            push Not at hpe
            obtain ⟨u, huS, hdomu⟩ := hpe hadj hdomw
            obtain ⟨huS', huw⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
            refine ⟨⟨u, huw⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr huS'), ?_⟩
            rcases hdomu with hx | hy
            · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
            · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
        · refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr
            (mem_restrictFinsetToDeleteVertex.mpr (Finset.mem_coe.mp hwS)), ?_⟩
          rcases hdomw with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
      have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD
      have hrcard := card_restrictFinsetToDeleteVertex_of_mem (v := v) hvS
      omega
    · have hval : (G.induce U).vertexEdgeDominationNumber = 1 := by omega
      obtain ⟨T, hTdom, hTcard⟩ := (G.induce U).exists_isVertexEdgeDominatingSet_card_eq
      rw [hval, Finset.card_eq_one] at hTcard
      obtain ⟨xU, rfl⟩ := hTcard
      let D : Finset {w : V // w ≠ v} := insert ⟨xU.1, xU.2.1⟩ (restrictFinsetToDeleteVertex v S)
      have hD : (G.deleteVertex v).IsVertexEdgeDominatingSet (D : Set {w : V // w ≠ v}) := by
        intro a b hadj
        obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
        by_cases hwv : w = v
        · subst hwv
          by_cases hpe : s(a.1, b.1) ∈ vePrivateEdges G w (S : Set V)
          · have haU : a.1 ∈ U := ⟨a.2, s(a.1, b.1), hpe, Sym2.mem_mk_left a.1 b.1⟩
            have hbU : b.1 ∈ U := ⟨b.2, s(a.1, b.1), hpe, Sym2.mem_mk_right a.1 b.1⟩
            obtain ⟨z, hzT, hdomz⟩ := hTdom (x := ⟨a.1, haU⟩) (y := ⟨b.1, hbU⟩) hadj
            rw [Finset.coe_singleton, Set.mem_singleton_iff] at hzT
            rw [hzT] at hdomz
            refine ⟨⟨xU.1, xU.2.1⟩, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), ?_⟩
            rcases hdomz with ha | hb
            · have ha' : a.1 ∈ G.closedNeighborSet xU.1 :=
                ha.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr
              exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr ha')
            · have hb' : b.1 ∈ G.closedNeighborSet xU.1 :=
                hb.elim (fun h ↦ Or.inl (congrArg Subtype.val h)) Or.inr
              exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hb')
          · rw [mk_mem_vePrivateEdges_iff] at hpe
            push Not at hpe
            obtain ⟨u, huS, hdomu⟩ := hpe hadj hdomw
            obtain ⟨huS', huw⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
            refine ⟨⟨u, huw⟩, Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (mem_restrictFinsetToDeleteVertex.mpr huS')), ?_⟩
            rcases hdomu with ha | hb
            · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr ha)
            · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hb)
        · refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (mem_restrictFinsetToDeleteVertex.mpr (Finset.mem_coe.mp hwS))), ?_⟩
          rcases hdomw with ha | hb
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr ha)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hb)
      have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD
      have hDcard : D.card ≤ (restrictFinsetToDeleteVertex v S).card + 1 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hrcard := card_restrictFinsetToDeleteVertex_of_mem (v := v) hvS
      omega
  exact hasInducedTwoK2_or_hasCycleFive_of_two_le_vertexEdgeDominationNumber hge2

end ForbiddenSubgraphs

/-! ### 2. Distance Between $V^+(G)$ and $V^-(G)$ and Figure 1 Sharpness
(Theorem 2.13, Corollary 2.14) -/

section DistanceAndSharpness

variable {V : Type*}

/-- **Theorem 2.13**: For any two vertices $u \in V^+(G)$ and $v \in V^-(G)$,
$u \ne v$ and $uv \notin E(G)$, so $d(u, v) \ge 2$ (both in `edist` across components and in
`dist` within the same component). -/
theorem not_adj_of_mem_veRemovePlus_of_mem_veRemoveMinus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hu : u ∈ veRemovePlus G) (hv : v ∈ veRemoveMinus G) :
    u ≠ v ∧ ¬ G.Adj u v := by
  refine ⟨fun h ↦ Set.disjoint_left.mp (veRemove_pairwiseDisjoint G).2.1 hv (h ▸ hu),
    fun hadjuv ↦ ?_⟩
  obtain ⟨Sv, hSv⟩ := (G.deleteVertex v).minVertexEdgeDominatingSets_nonempty
  have hunot : u ∉ embedFinsetFromDeleteVertex v Sv := by
    intro huSv
    obtain ⟨hSvdom, hSvcard⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets Sv).mp hSv
    have hsub := deleteVertex_vertexEdgeDominationNumber_eq_sub_one hv
    have hSvG : G.IsVertexEdgeDominatingSet
        ((embedFinsetFromDeleteVertex v Sv : Finset V) : Set V) := by
      intro x y hadj
      by_cases hxv : x = v
      · subst hxv
        exact ⟨u, Finset.mem_coe.mpr huSv,
          Or.inl ((G.mem_closedNeighborSet u x).mpr (Or.inr hadjuv))⟩
      · by_cases hyv : y = v
        · subst hyv
          exact ⟨u, Finset.mem_coe.mpr huSv,
            Or.inr ((G.mem_closedNeighborSet u y).mpr (Or.inr hadjuv))⟩
        · obtain ⟨w, hwSv, hdomw⟩ := hSvdom (x := ⟨x, hxv⟩) (y := ⟨y, hyv⟩) hadj
          refine ⟨w.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨w.2, hwSv⟩), ?_⟩
          rcases hdomw with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)
    have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSvG
    simp only [card_embedFinsetFromDeleteVertex] at hle
    omega
  have hins := insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus hv hSv
    (G.self_mem_closedNeighborSet v)
  have hufix : u ∈ insert v (embedFinsetFromDeleteVertex v Sv) :=
    veRemovePlus_subset_veFixedVertices G hu _ hins
  simp only [Finset.mem_insert] at hufix
  rcases hufix with rfl | huSv
  · exact Set.disjoint_left.mp (veRemove_pairwiseDisjoint G).2.1 hv hu
  · exact hunot huSv

/-- **Theorem 2.13 (`\label{thm6}`, `edist` form)**: For $u \in V^+(G)$ and $v \in V^-(G)$,
$2 \le d_G(u, v)$ in `ℕ∞`. -/
theorem two_le_edist_of_mem_veRemovePlus_of_mem_veRemoveMinus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hu : u ∈ veRemovePlus G) (hv : v ∈ veRemoveMinus G) :
    2 ≤ G.edist u v := by
  obtain ⟨hne, hnadj⟩ := not_adj_of_mem_veRemovePlus_of_mem_veRemoveMinus hu hv
  by_contra! hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  rw [← hk] at hlt
  norm_cast at hlt
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hne (G.edist_eq_zero_iff.mp hk.symm)
  · have hk1 : k = 1 := by omega
    subst hk1
    exact hnadj (G.edist_eq_one_iff_adj.mp (by simpa using hk.symm))

/-- **Theorem 2.13 (`\label{thm6}`, `dist` form)**: If $u \in V^+(G)$ and $v \in V^-(G)$ lie in
the same connected component of `G`, then $2 \le G.\mathrm{dist}\;u\;v$. -/
theorem two_le_dist_of_mem_veRemovePlus_of_mem_veRemoveMinus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hu : u ∈ veRemovePlus G) (hv : v ∈ veRemoveMinus G)
    (hreach : G.Reachable u v) :
    2 ≤ G.dist u v := by
  have hed := two_le_edist_of_mem_veRemovePlus_of_mem_veRemoveMinus hu hv
  rw [← hreach.coe_dist_eq_edist] at hed
  exact Nat.cast_le.mp hed

/-- **Corollary 2.14**: Let $G$ be a graph and $v \in V^+(G)$. Then
$N_G(v) \subseteq V^+(G) \cup V^0(G)$. -/
theorem neighborSet_subset_veRemovePlus_union_veRemoveZero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ veRemovePlus G) :
    G.neighborSet v ⊆ veRemovePlus G ∪ veRemoveZero G := by
  intro w hw
  have hwuniv : w ∈ veRemoveMinus G ∪ veRemoveZero G ∪ veRemovePlus G := by
    rw [veRemove_union_eq_univ]; exact Set.mem_univ w
  rcases hwuniv with (hwmin | hwzero) | hwplus
  · exact False.elim ((not_adj_of_mem_veRemovePlus_of_mem_veRemoveMinus hv hwmin).2 hw)
  · exact Or.inr hwzero
  · exact Or.inl hwplus

/-- Helper constructor for symmetric simple graphs on `Fin n` from an explicit list of unordered
pairs. -/
def graphFromPairs (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ p ∈ edges, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
  symm.symm := by
    rintro u v ⟨hne, p, hp, h⟩
    exact ⟨hne.symm, p, hp, h.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩
  loopless.irrefl := fun _ ⟨hne, _⟩ ↦ hne rfl

/-- Decidability of adjacency in `graphFromPairs n edges`. -/
local instance instDecidableRelGraphFromPairs (n : ℕ) (edges : List (Fin n × Fin n)) :
    DecidableRel (graphFromPairs n edges).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ p ∈ edges, (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)))

/-- **Figure 1(a)**: The 8-vertex tree `fig1aGraph` on `Fin 8` with center $u = 0$,
two $P_2$ arms ($0-1-2$ and $0-3-4$), and one $P_3$ arm ($0-5-6-7$), where $u = 0 \in V^+(G)$ and
$v = 6 \in V_{\mathrm{free}}^-(G)$ satisfy $d(u, v) = 2$. -/
def fig1aGraph : SimpleGraph (Fin 8) :=
  graphFromPairs 8 [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (6, 7)]

/-- Decidability of adjacency in `fig1aGraph`. -/
local instance instDecidableRelFig1a : DecidableRel fig1aGraph.Adj :=
  instDecidableRelGraphFromPairs 8 [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (6, 7)]

private lemma not_isVeDom_of_card_le_one {W : Type*} (w0 : W)
    {G : SimpleGraph W} (h1 : ∀ a : W, ¬ G.IsVertexEdgeDominatingSet (({a} : Finset W) : Set W))
    {S : Finset W} (hS : G.IsVertexEdgeDominatingSet (S : Set W)) (hcard : S.card ≤ 1) :
    False := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact h1 w0 (hS.mono (by simp only [Finset.coe_empty, Set.empty_subset]))
  · have hsub : S ⊆ {a} := by
      intro x hx
      rw [Finset.mem_singleton]
      by_contra hxa
      have h2 : ({x, a} : Finset W).card ≤ S.card :=
        Finset.card_le_card (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ha))
      rw [Finset.card_pair hxa] at h2
      omega
    exact h1 a (hS.mono (Finset.coe_subset.mpr hsub))

private lemma not_isVeDom_of_card_le_two {W : Type*} [DecidableEq W] (w0 : W)
    {G : SimpleGraph W}
    (h2 : ∀ a b : W, ¬ G.IsVertexEdgeDominatingSet (({a, b} : Finset W) : Set W))
    {S : Finset W} (hS : G.IsVertexEdgeDominatingSet (S : Set W)) (hcard : S.card ≤ 2) :
    False := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact h2 w0 w0 (hS.mono (by simp only [Finset.coe_empty, Set.empty_subset]))
  · rcases (S.erase a).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
    · have hsub : S ⊆ {a, a} := by
        intro x hx
        by_cases hxa : x = a
        · simp [hxa]
        · exfalso
          have hx' : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
          rw [hemp] at hx'
          exact Finset.notMem_empty x hx'
      exact h2 a a (hS.mono (Finset.coe_subset.mpr hsub))
    · have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
      have hsub : S ⊆ {a, b} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hnot
        have h3 : ({x, a, b} : Finset W).card ≤ S.card :=
          Finset.card_le_card (Finset.insert_subset hx
            (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hbS)))
        rw [Finset.card_insert_of_notMem, Finset.card_pair hba.symm] at h3
        · omega
        · simp [hnot.1, hnot.2]
      exact h2 a b (hS.mono (Finset.coe_subset.mpr hsub))

/-- **Theorem 2.13 Sharpness (`\label{thm6}`, Figure 1(a))**: In `fig1aGraph`,
$\gamma_{ve}(G) = 2$, $\gamma_{ve}(G - u) = 3$ ($u = 0 \in V^+(G)$),
$\gamma_{ve}(G - v) = 1$ ($v = 6 \in V_{\mathrm{free}}^-(G)$), and $d(u, v) = 2$. -/
theorem fig1aGraph_sharpness :
    fig1aGraph.vertexEdgeDominationNumber = 2 ∧
      (fig1aGraph.deleteVertex 0).vertexEdgeDominationNumber = 3 ∧
      (fig1aGraph.deleteVertex 6).vertexEdgeDominationNumber = 1 ∧
      (0 : Fin 8) ∈ veRemovePlus fig1aGraph ∧
      (6 : Fin 8) ∈ veFreeMinus fig1aGraph ∧
      fig1aGraph.dist 0 6 = 2 := by
  have hgam : fig1aGraph.vertexEdgeDominationNumber = 2 := by
    refine le_antisymm ?_ ?_
    · have hS : fig1aGraph.IsVertexEdgeDominatingSet (({0, 6} : Finset (Fin 8)) : Set (Fin 8)) := by
        decide
      exact (fig1aGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans
        (by decide)
    · by_contra! hlt
      obtain ⟨S, hS, hcard⟩ := fig1aGraph.exists_isVertexEdgeDominatingSet_card_eq
      exact not_isVeDom_of_card_le_one 0 (by decide) hS (by omega)
  have hdel0 : (fig1aGraph.deleteVertex 0).vertexEdgeDominationNumber = 3 := by
    refine le_antisymm ?_ ?_
    · have hS : (fig1aGraph.deleteVertex 0).IsVertexEdgeDominatingSet
          (({⟨1, by decide⟩, ⟨3, by decide⟩, ⟨6, by decide⟩} :
            Finset {w : Fin 8 // w ≠ 0}) : Set {w : Fin 8 // w ≠ 0}) := by decide
      exact ((fig1aGraph.deleteVertex 0).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS).trans (by decide)
    · by_contra! hlt
      obtain ⟨S, hS, hcard⟩ := (fig1aGraph.deleteVertex 0).exists_isVertexEdgeDominatingSet_card_eq
      exact not_isVeDom_of_card_le_two ⟨1, by decide⟩ (by decide) hS (by omega)
  have hdel6 : (fig1aGraph.deleteVertex 6).vertexEdgeDominationNumber = 1 := by
    refine le_antisymm ?_ ?_
    · have hS : (fig1aGraph.deleteVertex 6).IsVertexEdgeDominatingSet
          (({⟨0, by decide⟩} : Finset {w : Fin 8 // w ≠ 6}) : Set {w : Fin 8 // w ≠ 6}) := by
        decide
      exact ((fig1aGraph.deleteVertex 6).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS).trans (by decide)
    · rw [one_le_vertexEdgeDominationNumber_iff]
      intro hbot
      have hadj : (fig1aGraph.deleteVertex 6).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
      rw [hbot] at hadj
      exact hadj
  have hu_plus : (0 : Fin 8) ∈ veRemovePlus fig1aGraph := by
    rw [mem_veRemovePlus]; omega
  have hv_minus : (6 : Fin 8) ∈ veRemoveMinus fig1aGraph := by
    rw [mem_veRemoveMinus]; omega
  have hv_freeminus : (6 : Fin 8) ∈ veFreeMinus fig1aGraph := by
    rw [← veRemoveMinus_eq_veFreeMinus]; exact hv_minus
  have hdist : fig1aGraph.dist 0 6 = 2 := by
    refine le_antisymm ?_ ?_
    · let hw : fig1aGraph.Walk 0 6 :=
        Walk.cons (by decide : fig1aGraph.Adj 0 5)
          (Walk.cons (by decide : fig1aGraph.Adj 5 6) Walk.nil)
      exact (fig1aGraph.dist_le hw).trans_eq rfl
    · have hreach : fig1aGraph.Reachable 0 6 :=
        (Walk.cons (by decide : fig1aGraph.Adj 0 5)
          (Walk.cons (by decide : fig1aGraph.Adj 5 6) Walk.nil)).reachable
      exact two_le_dist_of_mem_veRemovePlus_of_mem_veRemoveMinus hu_plus hv_minus hreach
  exact ⟨hgam, hdel0, hdel6, hu_plus, hv_freeminus, hdist⟩

/-- **Figure 1(b)**: The 10-vertex tree `fig1bGraph` on `Fin 10` consisting of a
central edge $0 - 1$ ($u = 0, v = 1$) with two $P_2$ arms attached at $0$ ($0-2-3$ and $0-4-5$)
and two $P_2$ arms attached at $1$ ($1-6-7$ and $1-8-9$). -/
def fig1bGraph : SimpleGraph (Fin 10) :=
  graphFromPairs 10 [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (1, 6), (6, 7), (1, 8), (8, 9)]

/-- Decidability of adjacency in `fig1bGraph`. -/
local instance instDecidableRelFig1b : DecidableRel fig1bGraph.Adj :=
  instDecidableRelGraphFromPairs 10
    [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (1, 6), (6, 7), (1, 8), (8, 9)]

/-- **Corollary 2.14 Non-Strengthening (`\label{cor7}`, Figure 1(b))**: In `fig1bGraph`,
$u = 0$ and $v = 1$ are adjacent, $\gamma_{ve}(G) = 2$, and
$\gamma_{ve}(G - u) = \gamma_{ve}(G - v) = 3$, so $u, v \in V^+(G)$. -/
theorem fig1bGraph_adjacent_veRemovePlus :
    fig1bGraph.Adj 0 1 ∧
      fig1bGraph.vertexEdgeDominationNumber = 2 ∧
      (fig1bGraph.deleteVertex 0).vertexEdgeDominationNumber = 3 ∧
      (fig1bGraph.deleteVertex 1).vertexEdgeDominationNumber = 3 ∧
      (0 : Fin 10) ∈ veRemovePlus fig1bGraph ∧
      (1 : Fin 10) ∈ veRemovePlus fig1bGraph := by
  have hadj01 : fig1bGraph.Adj 0 1 := by decide
  have hgam : fig1bGraph.vertexEdgeDominationNumber = 2 := by
    refine le_antisymm ?_ ?_
    · have hS : fig1bGraph.IsVertexEdgeDominatingSet
          (({0, 1} : Finset (Fin 10)) : Set (Fin 10)) := by decide
      exact (fig1bGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans
        (by decide)
    · by_contra! hlt
      obtain ⟨S, hS, hcard⟩ := fig1bGraph.exists_isVertexEdgeDominatingSet_card_eq
      exact not_isVeDom_of_card_le_one 0 (by decide) hS (by omega)
  have hdel0 : (fig1bGraph.deleteVertex 0).vertexEdgeDominationNumber = 3 := by
    refine le_antisymm ?_ ?_
    · have hS : (fig1bGraph.deleteVertex 0).IsVertexEdgeDominatingSet
          (({⟨2, by decide⟩, ⟨4, by decide⟩, ⟨1, by decide⟩} :
            Finset {w : Fin 10 // w ≠ 0}) : Set {w : Fin 10 // w ≠ 0}) := by decide
      exact ((fig1bGraph.deleteVertex 0).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS).trans (by decide)
    · by_contra! hlt
      obtain ⟨S, hS, hcard⟩ := (fig1bGraph.deleteVertex 0).exists_isVertexEdgeDominatingSet_card_eq
      exact not_isVeDom_of_card_le_two ⟨1, by decide⟩ (by decide) hS (by omega)
  have hdel1 : (fig1bGraph.deleteVertex 1).vertexEdgeDominationNumber = 3 := by
    refine le_antisymm ?_ ?_
    · have hS : (fig1bGraph.deleteVertex 1).IsVertexEdgeDominatingSet
          (({⟨0, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩} :
            Finset {w : Fin 10 // w ≠ 1}) : Set {w : Fin 10 // w ≠ 1}) := by decide
      exact ((fig1bGraph.deleteVertex 1).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
        hS).trans (by decide)
    · by_contra! hlt
      obtain ⟨S, hS, hcard⟩ := (fig1bGraph.deleteVertex 1).exists_isVertexEdgeDominatingSet_card_eq
      exact not_isVeDom_of_card_le_two ⟨0, by decide⟩ (by decide) hS (by omega)
  exact ⟨hadj01, hgam, hdel0, hdel1, by rw [mem_veRemovePlus]; omega,
    by rw [mem_veRemovePlus]; omega⟩

end DistanceAndSharpness

end Papers.arxiv_2610_26912
