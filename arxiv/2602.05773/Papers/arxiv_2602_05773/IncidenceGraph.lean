module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yılmaz Arslanoğlu, "A Structural Equivalence of Symmetric TSP to a Constrained Group Steiner Tree
Problem", arXiv:2602.05773 (v1), https://arxiv.org/abs/2602.05773v1. Original paper copyright (c)
2026 Yılmaz Arslanoğlu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2602_05773.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Incidence Properties, Lemma 1, Anomaly Benchmarks, and Hamiltonian Cycle Bridge

This module develops the constraint consequences for (C1) and (C2), proves Lemma 1 (combinatorial
boundary identity) of `arXiv:2602.05773v1`, establishes the local vertex-star cardinality and Euler
characteristic formula $\chi(H_v) = |Y_v| - |K_v|$ together with general and concrete finite
benchmarks for all forbidden anomalies (Figure 3A non-manifold edge, Figure 3B bowtie singularity,
and Figure 2 closed cyclic fan), and proves the exact equivalence between `IsHamiltonianCycle`
and Mathlib's canonical `SimpleGraph.cycleGraph` / `SimpleGraph.Walk.IsHamiltonianCycle`.

## Main declarations

- `Papers.arxiv_2602_05773.Selection.SatisfiesC1.z_eq_x_of_isIncident`,
  `Papers.arxiv_2602_05773.Selection.SatisfiesC1.z_eq_one_iff`,
  `Papers.arxiv_2602_05773.Selection.SatisfiesC1.y_eq_one_of_x_eq_one`,
  `Papers.arxiv_2602_05773.Selection.SatisfiesC1.incidentTriangleSum_eq_card`,
  `Papers.arxiv_2602_05773.Selection.SatisfiesC2.y_eq_zero_iff`,
  `Papers.arxiv_2602_05773.Selection.SatisfiesC2.y_eq_one_iff`,
  `Papers.arxiv_2602_05773.eq_selectionOfTriangles_selectedTriangles`: incidence-linking and
  manifold-regularity characterizations.
- `Papers.arxiv_2602_05773.card_activeNode_eq`,
  `Papers.arxiv_2602_05773.card_edgeFinset_activeGraph_eq`,
  `Papers.arxiv_2602_05773.card_localNode_eq`,
  `Papers.arxiv_2602_05773.card_edgeFinset_localGraph_eq`,
  `Papers.arxiv_2602_05773.localEulerChar_eq_sub`: active and local graph cardinalities.
- `Papers.arxiv_2602_05773.neg_netWeight_eq_sum_boundaryEdges`,
  `Papers.arxiv_2602_05773.neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible`: Section 3,
  Lemma 1 ($-W(B') = \sum_{e \in \partial K} L_e$).
- `Papers.arxiv_2602_05773.not_satisfiesC2_of_three_le_incidentTriangleSum`,
  `Papers.arxiv_2602_05773.not_satisfiesC5_of_bowtie`,
  `Papers.arxiv_2602_05773.not_satisfiesC5_of_closedFan`,
  `Papers.arxiv_2602_05773.exists_nonManifoldEdge_fin5`,
  `Papers.arxiv_2602_05773.exists_bowtie_fin5`,
  `Papers.arxiv_2602_05773.exists_closedFan_fin4`: Figure 2/3 forbidden anomaly theorems and
  concrete witnesses.
- `Papers.arxiv_2602_05773.isHamiltonianCycle_iff_exists_equiv`,
  `Papers.arxiv_2602_05773.isHamiltonianCycle_iff_nonempty_iso_cycleGraph`,
  `Papers.arxiv_2602_05773.IsHamiltonianCycle.isHamiltonian_edgeSetGraph`,
  `Papers.arxiv_2602_05773.IsHamiltonianCycle.exists_walk_isHamiltonianCycle`: canonical Mathlib
  `SimpleGraph.cycleGraph` and `SimpleGraph.Walk.IsHamiltonianCycle` bridge.

## Source correspondence

- Section 2 (`note.tex`, lines 3095--3195): constraint consequences, `localEulerChar_eq_sub`.
- Figure 2 & Figure 3 (`note.tex`, lines 3119--3236): non-manifold edge, bowtie, and closed fan
  anomaly benchmarks.
- Section 3, Lemma 1 (`note.tex`, lines 3240--3255): `neg_netWeight_eq_sum_boundaryEdges`,
  `neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible`.
-/

public section

namespace Papers.arxiv_2602_05773

/-! ### 1. Constraint Consequences for (C1) and (C2) -/

section ConstraintConsequences

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under (C1), every incident pair $(t, e) \in A$ has $z_{t,e} = x_t$. -/
theorem Selection.SatisfiesC1.z_eq_x_of_isIncident {S : Selection V} (h1 : S.SatisfiesC1)
    {t : TriangleNode V} {e : EdgeNode V} (hte : IsIncident t e) :
    S.z t e = S.x t := by
  rw [Selection.satisfiesC1_def] at h1
  have hsum : ∑ e' ∈ incidentEdges t, S.z t e' = ∑ e' ∈ incidentEdges t, S.x t := by
    rw [h1.2.2 t, Finset.sum_const, card_incidentEdges, smul_eq_mul]
  exact (Finset.sum_eq_sum_iff_of_le (fun e' _ ↦ h1.2.1 t e')).mp hsum e
    (mem_incidentEdges.mpr hte)

/-- Under (C1), an incidence arc is selected ($z_{t,e} = 1$) if and only if triangle $t$ is
selected ($x_t = 1$) and $e \subset t$. -/
theorem Selection.SatisfiesC1.z_eq_one_iff {S : Selection V} (h1 : S.SatisfiesC1)
    {t : TriangleNode V} {e : EdgeNode V} :
    S.z t e = 1 ↔ S.x t = 1 ∧ IsIncident t e := by
  by_cases hte : IsIncident t e
  · rw [h1.z_eq_x_of_isIncident hte]
    exact ⟨fun h ↦ ⟨h, hte⟩, fun h ↦ h.1⟩
  · rw [S.hz_not_incident t e hte]
    exact ⟨fun h ↦ False.elim (Nat.zero_ne_one h), fun h ↦ False.elim (hte h.2)⟩

/-- Under (C1), every edge $e \subset t$ of a selected triangle $x_t = 1$ must be selected
($y_e = 1$). -/
theorem Selection.SatisfiesC1.y_eq_one_of_x_eq_one {S : Selection V} (h1 : S.SatisfiesC1)
    {t : TriangleNode V} {e : EdgeNode V} (hx : S.x t = 1) (hte : IsIncident t e) :
    S.y e = 1 := by
  have hz : S.z t e = 1 := by
    rw [h1.z_eq_x_of_isIncident hte, hx]
  have hzy : S.z t e ≤ S.y e := (Selection.satisfiesC1_def S).mp h1 |>.1 t e
  have hy1 : S.y e ≤ 1 := S.y_le_one e
  omega

/-- Under (C1), `S.incidentTriangleSum e` equals the number of selected triangles containing $e$. -/
theorem Selection.SatisfiesC1.incidentTriangleSum_eq_card {S : Selection V} (h1 : S.SatisfiesC1)
    (e : EdgeNode V) :
    S.incidentTriangleSum e = (S.selectedTriangles.filter (fun t ↦ IsIncident t e)).card := by
  rw [Selection.incidentTriangleSum_def]
  have hsum :
      (∑ t with IsIncident t e, S.z t e) =
        ∑ t with IsIncident t e, if S.x t = 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rw [h1.z_eq_x_of_isIncident ht]
    rcases S.hx t with h | h <;> simp [h]
  rw [hsum, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext t
  simp [and_comm]

/-- Under (C2), a primal edge $e$ is unselected ($y_e = 0$) if and only if
$\sum_{t \supset e} z_{t,e} = 0$. -/
theorem Selection.SatisfiesC2.y_eq_zero_iff {S : Selection V} (h2 : S.SatisfiesC2)
    (e : EdgeNode V) :
    S.y e = 0 ↔ S.incidentTriangleSum e = 0 := by
  have h2e := (Selection.satisfiesC2_def S).mp h2 e
  rcases S.hy e with hy | hy <;> omega

/-- Under (C2), a primal edge $e$ is selected ($y_e = 1$) if and only if
$\sum_{t \supset e} z_{t,e} \in \{1, 2\}$. -/
theorem Selection.SatisfiesC2.y_eq_one_iff {S : Selection V} (h2 : S.SatisfiesC2)
    (e : EdgeNode V) :
    S.y e = 1 ↔ S.incidentTriangleSum e = 1 ∨ S.incidentTriangleSum e = 2 := by
  have h2e := (Selection.satisfiesC2_def S).mp h2 e
  rcases S.hy e with hy | hy <;> omega

/-- Under (C2), the selected edges partition into boundary edges and internal edges. -/
theorem Selection.SatisfiesC2.selectedEdges_eq_boundaryEdges_union_internalEdges {S : Selection V}
    (h2 : S.SatisfiesC2) :
    S.selectedEdges = S.boundaryEdges ∪ S.internalEdges := by
  ext e
  simp [h2.y_eq_one_iff]

/-- For any triangle set $K \subseteq U$, `selectionOfTriangles K` automatically satisfies (C1). -/
theorem selectionOfTriangles_satisfiesC1 (K : Finset (TriangleNode V)) :
    (selectionOfTriangles K).SatisfiesC1 := by
  rw [Selection.satisfiesC1_def]
  refine ⟨?_, ?_, ?_⟩
  · intro t e
    simp only [selectionOfTriangles_z, selectionOfTriangles_y]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 ⟨t, h1.1, h1.2⟩)
    · exact Nat.zero_le _
    · exact le_rfl
  · intro t e
    simp only [selectionOfTriangles_z, selectionOfTriangles_x]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 h1.1)
    · exact Nat.zero_le _
    · exact le_rfl
  · intro t
    have hcongr :
        ∑ e ∈ incidentEdges t, (selectionOfTriangles K).z t e =
          ∑ _e ∈ incidentEdges t, (selectionOfTriangles K).x t := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [mem_incidentEdges, isIncident_iff] at he
      simp [he]
    rw [hcongr, Finset.sum_const, card_incidentEdges, smul_eq_mul]

/-- The incident triangle sum of `selectionOfTriangles K` at edge $e$ equals the number of
triangles in $K$ containing $e$. -/
theorem selectionOfTriangles_incidentTriangleSum (K : Finset (TriangleNode V)) (e : EdgeNode V) :
    (selectionOfTriangles K).incidentTriangleSum e =
      (K.filter (fun t ↦ IsIncident t e)).card := by
  rw [(selectionOfTriangles_satisfiesC1 K).incidentTriangleSum_eq_card,
    selectionOfTriangles_selectedTriangles]

/-- Any selection $S$ satisfying (C1) and (C2) is uniquely determined by its selected triangles
`S.selectedTriangles`. -/
theorem eq_selectionOfTriangles_selectedTriangles {S : Selection V}
    (h1 : S.SatisfiesC1) (h2 : S.SatisfiesC2) :
    S = selectionOfTriangles S.selectedTriangles := by
  ext t e
  · simp only [selectionOfTriangles_x, Selection.mem_selectedTriangles]
    rcases S.hx t with h | h <;> simp [h]
  · simp only [selectionOfTriangles_y, Selection.mem_selectedTriangles]
    split_ifs with h
    · rcases h with ⟨t, hxt, hte⟩
      exact h1.y_eq_one_of_x_eq_one hxt hte
    · rw [h2.y_eq_zero_iff, h1.incidentTriangleSum_eq_card, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro t ht hte
      rw [Selection.mem_selectedTriangles] at ht
      exact h ⟨t, ht, hte⟩
  · simp only [selectionOfTriangles_z, Selection.mem_selectedTriangles]
    split_ifs with h
    · exact h1.z_eq_one_iff.mpr h
    · rw [S.z_eq_zero_iff, Ne, h1.z_eq_one_iff]
      exact h

/-- Canonical graph homomorphism realizing the active subgraph `S.activeGraph` ($B'$) as a
subgraph of the bipartite incidence graph `incidenceGraph V` ($B = (U \cup W, A)$). -/
def Selection.activeGraphHom (S : Selection V) : S.activeGraph →g incidenceGraph V where
  toFun := Subtype.val
  map_rel' := by
    intro u w hadj
    rcases (Selection.activeGraph_adj_iff S u w).mp hadj with
      ⟨t, e, hu, hw, hz⟩ | ⟨t, e, hu, hw, hz⟩
    · rw [hu, hw, incidenceGraph_adj_inl_inr]
      by_contra hnot
      have := S.hz_not_incident t e hnot
      omega
    · rw [hu, hw, incidenceGraph_adj_inr_inl]
      by_contra hnot
      have := S.hz_not_incident t e hnot
      omega

/-- Under incidence linking (C1), the active subgraph `S.activeGraph` ($B'$) embeds as an induced
subgraph of the bipartite incidence graph `incidenceGraph V` ($B = (U \cup W, A)$). -/
def Selection.activeGraphEmbeddingOfSatisfiesC1 {S : Selection V} (h1 : S.SatisfiesC1) :
    S.activeGraph ↪g incidenceGraph V where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by
    intro u w
    constructor
    · intro hadj
      change (incidenceGraph V).Adj u.1 w.1 at hadj
      rcases u with ⟨t | e, hu⟩ <;> rcases w with ⟨t' | e', hw⟩
      · exact False.elim (not_incidenceGraph_adj_inl_inl t t' hadj)
      · rw [incidenceGraph_adj_inl_inr] at hadj
        exact (Selection.activeGraph_adj_inl_inr_iff S hu hw).mpr
          (h1.z_eq_one_iff.mpr ⟨(S.isActiveNode_inl t).mp hu, hadj⟩)
      · rw [incidenceGraph_adj_inr_inl] at hadj
        exact (Selection.activeGraph_adj_inr_inl_iff S hu hw).mpr
          (h1.z_eq_one_iff.mpr ⟨(S.isActiveNode_inl t').mp hw, hadj⟩)
      · exact False.elim (not_incidenceGraph_adj_inr_inr e e' hadj)
    · exact S.activeGraphHom.map_rel'

end ConstraintConsequences

/-! ### 2. Active and Local Incidence Graph Cardinalities -/

section GraphCardinalities

variable {V : Type*} [Fintype V]

/-- Equivalence between `S.ActiveNode` and the disjoint union of `S.selectedTriangles` and
`S.selectedEdges`. -/
def activeNodeEquiv (S : Selection V) :
    S.ActiveNode ≃
      {t : TriangleNode V // t ∈ S.selectedTriangles} ⊕
        {e : EdgeNode V // e ∈ S.selectedEdges} where
  toFun u :=
    match u with
    | ⟨Sum.inl t, h⟩ =>
      Sum.inl ⟨t, Selection.mem_selectedTriangles.mpr ((S.isActiveNode_inl t).mp h)⟩
    | ⟨Sum.inr e, h⟩ =>
      Sum.inr ⟨e, Selection.mem_selectedEdges.mpr ((S.isActiveNode_inr e).mp h)⟩
  invFun s :=
    match s with
    | Sum.inl ⟨t, ht⟩ =>
      ⟨Sum.inl t, (S.isActiveNode_inl t).mpr (Selection.mem_selectedTriangles.mp ht)⟩
    | Sum.inr ⟨e, he⟩ =>
      ⟨Sum.inr e, (S.isActiveNode_inr e).mpr (Selection.mem_selectedEdges.mp he)⟩
  left_inv u := by rcases u with ⟨t | e, h⟩ <;> rfl
  right_inv s := by rcases s with ⟨t, ht⟩ | ⟨e, he⟩ <;> rfl

/-- The number of active vertices $|V(B')|$ equals $|K| + |Y|$. -/
theorem card_activeNode_eq (S : Selection V) :
    Fintype.card S.ActiveNode = S.selectedTriangles.card + S.selectedEdges.card := by
  rw [Fintype.card_congr (activeNodeEquiv S), Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe]

variable [DecidableEq V]

/-- Under (C1), the number of active edges $|E(B')|$ in `S.activeGraph` equals $3 |K|$, since each
selected triangle has degree $3$ in the bipartite graph $B'$. -/
theorem card_edgeFinset_activeGraph_eq {S : Selection V} (h1 : S.SatisfiesC1) :
    S.activeGraph.edgeFinset.card = 3 * S.selectedTriangles.card := by
  classical
  have hbij :
      (S.selectedTriangles.sigma incidentEdges).card = S.activeGraph.edgeFinset.card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hp' := Finset.mem_sigma.mp hp
        have ht := Selection.mem_selectedTriangles.mp hp'.1
        have he := mem_incidentEdges.mp hp'.2
        s(⟨Sum.inl p.1, (S.isActiveNode_inl p.1).mpr ht⟩,
          ⟨Sum.inr p.2, (S.isActiveNode_inr p.2).mpr (h1.y_eq_one_of_x_eq_one ht he)⟩))
      ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_sigma.mp hp
      have ht := Selection.mem_selectedTriangles.mp hp'.1
      have he := mem_incidentEdges.mp hp'.2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Selection.activeGraph_adj_inl_inr_iff]
      exact h1.z_eq_one_iff.mpr ⟨ht, he⟩
    · rintro ⟨t₁, e₁⟩ _ ⟨t₂, e₂⟩ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h11, h22⟩ | ⟨h12, _⟩
      · cases h11; cases h22; rfl
      · cases h12
    · intro edge hedge
      rw [SimpleGraph.mem_edgeFinset] at hedge
      induction edge using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet, Selection.activeGraph_adj_iff] at hedge
        rcases hedge with ⟨t, e, hu, hw, hzte⟩ | ⟨t, e, hu, hw, hzte⟩
        · have hxt_inc := h1.z_eq_one_iff.mp hzte
          refine ⟨⟨t, e⟩, Finset.mem_sigma.mpr
            ⟨Selection.mem_selectedTriangles.mpr hxt_inc.1,
             mem_incidentEdges.mpr hxt_inc.2⟩, ?_⟩
          dsimp only
          have hu_eq : (⟨Sum.inl t, (S.isActiveNode_inl t).mpr hxt_inc.1⟩ : S.ActiveNode) = u :=
            Subtype.ext hu.symm
          have hw_eq :
              (⟨Sum.inr e, (S.isActiveNode_inr e).mpr
                (h1.y_eq_one_of_x_eq_one hxt_inc.1 hxt_inc.2)⟩ : S.ActiveNode) = w :=
            Subtype.ext hw.symm
          rw [hu_eq, hw_eq]
        · have hxt_inc := h1.z_eq_one_iff.mp hzte
          refine ⟨⟨t, e⟩, Finset.mem_sigma.mpr
            ⟨Selection.mem_selectedTriangles.mpr hxt_inc.1,
             mem_incidentEdges.mpr hxt_inc.2⟩, ?_⟩
          dsimp only
          have hw_eq : (⟨Sum.inl t, (S.isActiveNode_inl t).mpr hxt_inc.1⟩ : S.ActiveNode) = w :=
            Subtype.ext hw.symm
          have hu_eq :
              (⟨Sum.inr e, (S.isActiveNode_inr e).mpr
                (h1.y_eq_one_of_x_eq_one hxt_inc.1 hxt_inc.2)⟩ : S.ActiveNode) = u :=
            Subtype.ext hu.symm
          rw [hw_eq, hu_eq, Sym2.eq_swap]
  rw [← hbij, Finset.card_sigma]
  have hsum :
      (∑ t ∈ S.selectedTriangles, (incidentEdges t).card) = ∑ _t ∈ S.selectedTriangles, 3 :=
    Finset.sum_congr rfl fun t _ ↦ card_incidentEdges t
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Equivalence between `S.LocalNode v` and the disjoint union of `S.selectedTrianglesThrough v`
and `S.selectedEdgesThrough v`. -/
def localNodeEquiv (S : Selection V) (v : V) :
    S.LocalNode v ≃
      {t : TriangleNode V // t ∈ S.selectedTrianglesThrough v} ⊕
        {e : EdgeNode V // e ∈ S.selectedEdgesThrough v} where
  toFun u :=
    match u with
    | ⟨Sum.inl t, h⟩ =>
      Sum.inl ⟨t, Selection.mem_selectedTrianglesThrough.mpr ((S.isLocalNode_inl v t).mp h)⟩
    | ⟨Sum.inr e, h⟩ =>
      Sum.inr ⟨e, Selection.mem_selectedEdgesThrough.mpr ((S.isLocalNode_inr v e).mp h)⟩
  invFun s :=
    match s with
    | Sum.inl ⟨t, ht⟩ =>
      ⟨Sum.inl t, (S.isLocalNode_inl v t).mpr (Selection.mem_selectedTrianglesThrough.mp ht)⟩
    | Sum.inr ⟨e, he⟩ =>
      ⟨Sum.inr e, (S.isLocalNode_inr v e).mpr (Selection.mem_selectedEdgesThrough.mp he)⟩
  left_inv u := by rcases u with ⟨t | e, h⟩ <;> rfl
  right_inv s := by rcases s with ⟨t, ht⟩ | ⟨e, he⟩ <;> rfl

/-- The number of vertices $|V(H_v)|$ in the local incidence subgraph $H_v$ equals
$|K_v| + |Y_v|$. -/
theorem card_localNode_eq (S : Selection V) (v : V) :
    Fintype.card (S.LocalNode v) =
      (S.selectedTrianglesThrough v).card + (S.selectedEdgesThrough v).card := by
  rw [Fintype.card_congr (localNodeEquiv S v), Fintype.card_sum, Fintype.card_coe,
    Fintype.card_coe]

/-- Under (C1), the number of edges $|E(H_v)|$ in the local incidence subgraph $H_v$ at city $v$
equals $2 |K_v|$, because each selected triangle $t \in K_v$ is incident to exactly 2 edges of $t$
passing through $v$. -/
theorem card_edgeFinset_localGraph_eq {S : Selection V} (h1 : S.SatisfiesC1) (v : V) :
    (S.localGraph v).edgeFinset.card = 2 * (S.selectedTrianglesThrough v).card := by
  classical
  have hbij :
      ((S.selectedTrianglesThrough v).sigma (fun t ↦ incidentEdgesThrough t v)).card =
        (S.localGraph v).edgeFinset.card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hp' := Finset.mem_sigma.mp hp
        have ht := Selection.mem_selectedTrianglesThrough.mp hp'.1
        have he := mem_incidentEdgesThrough.mp hp'.2
        s(⟨Sum.inl p.1, (S.isLocalNode_inl v p.1).mpr ht⟩,
          ⟨Sum.inr p.2,
            (S.isLocalNode_inr v p.2).mpr ⟨h1.y_eq_one_of_x_eq_one ht.1 he.1, he.2⟩⟩))
      ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_sigma.mp hp
      have ht := Selection.mem_selectedTrianglesThrough.mp hp'.1
      have he := mem_incidentEdgesThrough.mp hp'.2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Selection.localGraph_adj_iff,
        Selection.activeGraph_adj_iff]
      simp only [Selection.localToActive_val]
      exact Or.inl ⟨p.1, p.2, rfl, rfl, h1.z_eq_one_iff.mpr ⟨ht.1, he.1⟩⟩
    · rintro ⟨t₁, e₁⟩ _ ⟨t₂, e₂⟩ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h11, h22⟩ | ⟨h12, _⟩
      · cases h11; cases h22; rfl
      · cases h12
    · intro edge hedge
      rw [SimpleGraph.mem_edgeFinset] at hedge
      induction edge using Sym2.ind with
      | _ u w =>
        rw [SimpleGraph.mem_edgeSet, Selection.localGraph_adj_iff,
          Selection.activeGraph_adj_iff] at hedge
        simp only [Selection.localToActive_val] at hedge
        rcases hedge with ⟨t, e, hu, hw, hzte⟩ | ⟨t, e, hu, hw, hzte⟩
        · have hxt_inc := h1.z_eq_one_iff.mp hzte
          have hu_loc : S.IsLocalNode v (Sum.inl t) := by rw [← hu]; exact u.2
          have hw_loc : S.IsLocalNode v (Sum.inr e) := by rw [← hw]; exact w.2
          have hu_pair := (S.isLocalNode_inl v t).mp hu_loc
          have hw_pair := (S.isLocalNode_inr v e).mp hw_loc
          refine ⟨⟨t, e⟩, Finset.mem_sigma.mpr
            ⟨Selection.mem_selectedTrianglesThrough.mpr hu_pair,
             mem_incidentEdgesThrough.mpr ⟨hxt_inc.2, hw_pair.2⟩⟩, ?_⟩
          dsimp only
          have hu_eq : (⟨Sum.inl t, hu_loc⟩ : S.LocalNode v) = u := Subtype.ext hu.symm
          have hw_eq :
              (⟨Sum.inr e, (S.isLocalNode_inr v e).mpr
                ⟨h1.y_eq_one_of_x_eq_one hu_pair.1 hxt_inc.2, hw_pair.2⟩⟩ : S.LocalNode v) = w :=
            Subtype.ext hw.symm
          rw [hu_eq, hw_eq]
        · have hxt_inc := h1.z_eq_one_iff.mp hzte
          have hw_loc : S.IsLocalNode v (Sum.inl t) := by rw [← hw]; exact w.2
          have hu_loc : S.IsLocalNode v (Sum.inr e) := by rw [← hu]; exact u.2
          have hw_pair := (S.isLocalNode_inl v t).mp hw_loc
          have hu_pair := (S.isLocalNode_inr v e).mp hu_loc
          refine ⟨⟨t, e⟩, Finset.mem_sigma.mpr
            ⟨Selection.mem_selectedTrianglesThrough.mpr hw_pair,
             mem_incidentEdgesThrough.mpr ⟨hxt_inc.2, hu_pair.2⟩⟩, ?_⟩
          dsimp only
          have hw_eq : (⟨Sum.inl t, hw_loc⟩ : S.LocalNode v) = w := Subtype.ext hw.symm
          have hu_eq :
              (⟨Sum.inr e, (S.isLocalNode_inr v e).mpr
                ⟨h1.y_eq_one_of_x_eq_one hw_pair.1 hxt_inc.2, hu_pair.2⟩⟩ : S.LocalNode v) = u :=
            Subtype.ext hu.symm
          rw [hw_eq, hu_eq, Sym2.eq_swap]
  rw [← hbij, Finset.card_sigma]
  have hsum :
      (∑ t ∈ S.selectedTrianglesThrough v, (incidentEdgesThrough t v).card) =
        ∑ _t ∈ S.selectedTrianglesThrough v, 2 := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Selection.mem_selectedTrianglesThrough] at ht
    exact card_incidentEdgesThrough_of_mem ht.2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Under (C1), the local Euler characteristic at city $v$ simplifies to
$\chi(H_v) = |Y_v| - |K_v|$. -/
theorem localEulerChar_eq_sub {S : Selection V} (h1 : S.SatisfiesC1) (v : V) :
    S.localEulerChar v =
      ((S.selectedEdgesThrough v).card : ℤ) - ((S.selectedTrianglesThrough v).card : ℤ) := by
  rw [Selection.localEulerChar_def, card_localNode_eq, card_edgeFinset_localGraph_eq h1]
  omega

end GraphCardinalities

/-! ### 3. Section 3, Lemma 1: Combinatorial Boundary Identity -/

section BoundaryIdentity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under manifold regularity (C2) alone, the negated net weight $-W(B')$ equals the sum of primal
edge lengths over the boundary $\partial K = S.\mathrm{boundaryEdges}$. -/
theorem neg_netWeight_eq_sum_boundaryEdges (L : EdgeNode V → ℝ) {S : Selection V}
    (h2 : S.SatisfiesC2) :
    -S.netWeight L = ∑ e ∈ S.boundaryEdges, L e := by
  have hdouble :
      (∑ t : TriangleNode V, ∑ e ∈ incidentEdges t, (S.z t e : ℝ) * L e) =
        ∑ e : EdgeNode V, (S.incidentTriangleSum e : ℝ) * L e := by
    have hinner :
        ∀ t : TriangleNode V,
          (∑ e ∈ incidentEdges t, (S.z t e : ℝ) * L e) =
            ∑ e : EdgeNode V, (S.z t e : ℝ) * L e := by
      intro t
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
      rw [mem_incidentEdges] at he
      simp [S.hz_not_incident t e he]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, S.sum_z_eq_incidentTriangleSum]
  have hneg :
      -S.netWeight L =
        ∑ e : EdgeNode V, (2 * (S.y e : ℝ) - (S.incidentTriangleSum e : ℝ)) * L e := by
    rw [Selection.netWeight_def, hdouble, neg_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hneg, ← Finset.sum_subset (Finset.subset_univ S.boundaryEdges)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Selection.mem_boundaryEdges] at he
    have hy : S.y e = 1 := (h2.y_eq_one_iff e).mpr (Or.inl he)
    rw [he, hy]
    ring
  · intro e _ he
    rw [Selection.mem_boundaryEdges] at he
    rcases S.hy e with hy0 | hy1
    · have hsum0 : S.incidentTriangleSum e = 0 := (h2.y_eq_zero_iff e).mp hy0
      simp [hy0, hsum0]
    · rcases (h2.y_eq_one_iff e).mp hy1 with hsum1 | hsum2
      · exact False.elim (he hsum1)
      · simp [hy1, hsum2]

/-- Section 3, Lemma 1 (Combinatorial boundary identity): for any admissible selection $S$
satisfying (C1)--(C5), the negated net weight $-W(B')$ equals the total length of the boundary
$\partial K$: $-W(B') = \sum_{e \in \partial K} L_e$. -/
theorem neg_netWeight_eq_sum_boundaryEdges_of_isAdmissible (L : EdgeNode V → ℝ) {S : Selection V}
    (h : S.IsAdmissible) :
    -S.netWeight L = ∑ e ∈ S.boundaryEdges, L e :=
  neg_netWeight_eq_sum_boundaryEdges L ((Selection.isAdmissible_def S).mp h).2.1

end BoundaryIdentity

/-! ### 4. Figure 2 and Figure 3 Forbidden Anomaly Benchmarks -/

section AnomalyBenchmarks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Figure 3A benchmark (non-manifold edge): if a primal edge $e$ has at least 3 selected
incident triangles ($\sum_{t \supset e} z_{t,e} \ge 3$), then $S$ violates manifold regularity
(C2). -/
theorem not_satisfiesC2_of_three_le_incidentTriangleSum {S : Selection V} {e : EdgeNode V}
    (h : 3 ≤ S.incidentTriangleSum e) :
    ¬S.SatisfiesC2 := by
  intro h2
  have h2e := ((Selection.satisfiesC2_def S).mp h2 e).2
  have hy := S.y_le_one e
  omega

/-- Figure 3B benchmark (bowtie singularity): if city $v$ has 2 selected incident triangles
($|K_v| = 2$) and 4 selected incident primal edges ($|Y_v| = 4$), as when two triangles meet only at
$v$, then $\chi(H_v) = 2$. -/
theorem localEulerChar_eq_two_of_bowtie {S : Selection V} (h1 : S.SatisfiesC1) {v : V}
    (ht : (S.selectedTrianglesThrough v).card = 2)
    (he : (S.selectedEdgesThrough v).card = 4) :
    S.localEulerChar v = 2 := by
  rw [localEulerChar_eq_sub h1, ht, he]
  rfl

/-- Figure 3B benchmark (bowtie singularity): a bowtie vertex configuration with $|K_v| = 2$ and
$|Y_v| = 4$ under (C1) has $\chi(H_v) = 2 \neq 1$ and therefore violates (C5). -/
theorem not_satisfiesC5_of_bowtie {S : Selection V} (h1 : S.SatisfiesC1) {v : V}
    (ht : (S.selectedTrianglesThrough v).card = 2)
    (he : (S.selectedEdgesThrough v).card = 4) :
    ¬S.SatisfiesC5 := by
  intro h5
  have hchi := localEulerChar_eq_two_of_bowtie h1 ht he
  have h5v := (Selection.satisfiesC5_def S).mp h5 v
  omega

/-- Figure 2 closed-fan benchmark (cyclic vertex link): if a closed fan around city $v$ has equally
many incident selected triangles and selected edges ($|K_v| = |Y_v|$), then $\chi(H_v) = 0$. -/
theorem localEulerChar_eq_zero_of_closedFan {S : Selection V} (h1 : S.SatisfiesC1) {v : V}
    (hcard : (S.selectedEdgesThrough v).card = (S.selectedTrianglesThrough v).card) :
    S.localEulerChar v = 0 := by
  rw [localEulerChar_eq_sub h1, hcard]
  omega

/-- Figure 2 closed-fan benchmark (cyclic vertex link): a closed fan around city $v$ with
$|K_v| = |Y_v|$ under (C1) has $\chi(H_v) = 0 \neq 1$ and therefore violates (C5). -/
theorem not_satisfiesC5_of_closedFan {S : Selection V} (h1 : S.SatisfiesC1) {v : V}
    (hcard : (S.selectedEdgesThrough v).card = (S.selectedTrianglesThrough v).card) :
    ¬S.SatisfiesC5 := by
  intro h5
  have hchi := localEulerChar_eq_zero_of_closedFan h1 hcard
  have h5v := (Selection.satisfiesC5_def S).mp h5 v
  omega

/-- Concrete Figure 3A witness on `Fin 5`: three triangles `{0, 1, 2}`, `{0, 1, 3}`, `{0, 1, 4}`
sharing edge `{0, 1}` satisfy (C1) and violate (C2) with incident triangle sum $3$. -/
theorem exists_nonManifoldEdge_fin5 :
    ∃ (S : Selection (Fin 5)) (e : EdgeNode (Fin 5)),
      S.SatisfiesC1 ∧ S.incidentTriangleSum e = 3 ∧ ¬S.SatisfiesC2 := by
  let t₁ := mkTriangleNode (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
  let t₂ := mkTriangleNode (0 : Fin 5) 1 3 (by decide) (by decide) (by decide)
  let t₃ := mkTriangleNode (0 : Fin 5) 1 4 (by decide) (by decide) (by decide)
  let e₀ := mkEdgeNode (0 : Fin 5) 1 (by decide)
  let K : Finset (TriangleNode (Fin 5)) := {t₁, t₂, t₃}
  have hsum : (selectionOfTriangles K).incidentTriangleSum e₀ = 3 := by
    rw [selectionOfTriangles_incidentTriangleSum]
    have hfilt : K.filter (fun t ↦ IsIncident t e₀) = K := by
      rw [Finset.filter_eq_self]
      intro t ht
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;>
        · rw [isIncident_iff]
          intro x hx
          simp only [e₀, mkEdgeNode_val, t₁, t₂, t₃, mkTriangleNode_val, Finset.mem_insert,
            Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
    rw [hfilt]
    have h12 : t₁ ≠ t₂ := fun h ↦ by
      have hm : (2 : Fin 5) ∈ t₂.1 := by rw [← h]; simp [t₁]
      simp [t₂] at hm
    have h13 : t₁ ≠ t₃ := fun h ↦ by
      have hm : (2 : Fin 5) ∈ t₃.1 := by rw [← h]; simp [t₁]
      simp [t₃] at hm
    have h23 : t₂ ≠ t₃ := fun h ↦ by
      have hm : (3 : Fin 5) ∈ t₃.1 := by rw [← h]; simp [t₂]
      simp [t₃] at hm
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact ⟨selectionOfTriangles K, e₀, selectionOfTriangles_satisfiesC1 K, hsum,
    not_satisfiesC2_of_three_le_incidentTriangleSum hsum.ge⟩

/-- Concrete Figure 3B bowtie witness on `Fin 5`: two triangles `{0, 1, 2}` and `{0, 3, 4}` meeting
only at vertex `0` satisfy (C1) and (C2), have $\chi(H_0) = 2$, and violate (C5). -/
theorem exists_bowtie_fin5 :
    ∃ (S : Selection (Fin 5)) (v : Fin 5),
      S.SatisfiesC1 ∧ S.SatisfiesC2 ∧ S.localEulerChar v = 2 ∧ ¬S.SatisfiesC5 := by
  let t₁ := mkTriangleNode (0 : Fin 5) 1 2 (by decide) (by decide) (by decide)
  let t₂ := mkTriangleNode (0 : Fin 5) 3 4 (by decide) (by decide) (by decide)
  let K : Finset (TriangleNode (Fin 5)) := {t₁, t₂}
  have h1 := selectionOfTriangles_satisfiesC1 K
  have h2 : (selectionOfTriangles K).SatisfiesC2 := by
    rw [Selection.satisfiesC2_def]
    intro e
    rw [selectionOfTriangles_incidentTriangleSum, selectionOfTriangles_y]
    have hle : (K.filter (fun t ↦ IsIncident t e)).card ≤ K.card := Finset.card_filter_le _ _
    have hK : K.card ≤ 2 := Finset.card_le_two
    split_ifs with h
    · rcases h with ⟨t, ht, hinc⟩
      have hpos : 1 ≤ (K.filter (fun t ↦ IsIncident t e)).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hinc⟩⟩
      omega
    · have h0 : (K.filter (fun t ↦ IsIncident t e)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hinc
        exact h ⟨t, ht, hinc⟩
      omega
  have hKv : ((selectionOfTriangles K).selectedTrianglesThrough (0 : Fin 5)).card = 2 := by
    have heq : (selectionOfTriangles K).selectedTrianglesThrough (0 : Fin 5) = K := by
      ext t
      simp only [Selection.mem_selectedTrianglesThrough, selectionOfTriangles_x]
      constructor
      · intro h
        by_contra hnot
        simp [hnot] at h
      · intro ht
        simp only [ht, ↓reduceIte, true_and]
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> simp [t₁, t₂]
    rw [heq]
    have hne : t₁ ≠ t₂ := fun h ↦ by
      have hm : (1 : Fin 5) ∈ t₂.1 := by rw [← h]; simp [t₁]
      simp [t₂] at hm
    exact Finset.card_pair hne
  have hYv : ((selectionOfTriangles K).selectedEdgesThrough (0 : Fin 5)).card = 4 := by
    let e₁ := mkEdgeNode (0 : Fin 5) 1 (by decide)
    let e₂ := mkEdgeNode (0 : Fin 5) 2 (by decide)
    let e₃ := mkEdgeNode (0 : Fin 5) 3 (by decide)
    let e₄ := mkEdgeNode (0 : Fin 5) 4 (by decide)
    have heq : (selectionOfTriangles K).selectedEdgesThrough (0 : Fin 5) = {e₁, e₂, e₃, e₄} := by
      ext e
      simp only [Selection.mem_selectedEdgesThrough, ← Selection.mem_selectedEdges,
        mem_selectionOfTriangles_selectedEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨t, ht, hinc⟩, h0⟩
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
        have hsub : e.1 ⊆ t.1 := (isIncident_iff t e).mp hinc
        have her : (e.1.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, e.2]
        rcases Finset.card_eq_one.mp her with ⟨u, hu⟩
        have hu_mem : u ∈ e.1.erase 0 := by rw [hu]; exact Finset.mem_singleton_self u
        have hu_ne : u ≠ 0 := Finset.ne_of_mem_erase hu_mem
        have hu_t : u ∈ t.1 := hsub (Finset.mem_of_mem_erase hu_mem)
        have he_eq : e.1 = {0, u} := by
          have := Finset.insert_erase h0
          rw [hu] at this
          exact this.symm
        rcases ht with rfl | rfl
        · simp only [t₁, mkTriangleNode_val, Finset.mem_insert, Finset.mem_singleton] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · exact False.elim (hu_ne rfl)
          · exact Or.inl (Subtype.ext (by simpa [e₁] using he_eq))
          · exact Or.inr (Or.inl (Subtype.ext (by simpa [e₂] using he_eq)))
        · simp only [t₂, mkTriangleNode_val, Finset.mem_insert, Finset.mem_singleton] at hu_t
          rcases hu_t with rfl | rfl | rfl
          · exact False.elim (hu_ne rfl)
          · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by simpa [e₃] using he_eq))))
          · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by simpa [e₄] using he_eq))))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨t₁, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₁, t₁] at hx ⊢; tauto⟩, by simp [e₁]⟩
        · exact ⟨⟨t₁, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₂, t₁] at hx ⊢; tauto⟩, by simp [e₂]⟩
        · exact ⟨⟨t₂, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₃, t₂] at hx ⊢; tauto⟩, by simp [e₃]⟩
        · exact ⟨⟨t₂, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₄, t₂] at hx ⊢; tauto⟩, by simp [e₄]⟩
    rw [heq]
    have hne : ∀ (a b : Fin 5) (ha : (0 : Fin 5) ≠ a) (hb : (0 : Fin 5) ≠ b),
        a ≠ b → mkEdgeNode 0 a ha ≠ mkEdgeNode 0 b hb := by
      intro a b ha hb hab h
      have hm : a ∈ (mkEdgeNode 0 b hb).1 := by rw [← h]; simp
      simp only [mkEdgeNode_val, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1
      · exact ha h0.symm
      · exact hab h1
    have h12 : e₁ ≠ e₂ := hne 1 2 _ _ (by decide)
    have h13 : e₁ ≠ e₃ := hne 1 3 _ _ (by decide)
    have h14 : e₁ ≠ e₄ := hne 1 4 _ _ (by decide)
    have h23 : e₂ ≠ e₃ := hne 2 3 _ _ (by decide)
    have h24 : e₂ ≠ e₄ := hne 2 4 _ _ (by decide)
    have h34 : e₃ ≠ e₄ := hne 3 4 _ _ (by decide)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  exact ⟨selectionOfTriangles K, 0, h1, h2, localEulerChar_eq_two_of_bowtie h1 hKv hYv,
    not_satisfiesC5_of_bowtie h1 hKv hYv⟩

/-- Concrete Figure 2 closed cyclic fan witness on `Fin 4`: three triangles `{0, 1, 2}`,
`{0, 2, 3}`, `{0, 3, 1}` forming a closed umbrella around vertex `0` satisfy (C1) and (C2), have
$\chi(H_0) = 0$, and violate (C5). -/
theorem exists_closedFan_fin4 :
    ∃ (S : Selection (Fin 4)) (v : Fin 4),
      S.SatisfiesC1 ∧ S.SatisfiesC2 ∧ S.localEulerChar v = 0 ∧ ¬S.SatisfiesC5 := by
  let t₁ := mkTriangleNode (0 : Fin 4) 1 2 (by decide) (by decide) (by decide)
  let t₂ := mkTriangleNode (0 : Fin 4) 2 3 (by decide) (by decide) (by decide)
  let t₃ := mkTriangleNode (0 : Fin 4) 3 1 (by decide) (by decide) (by decide)
  let K : Finset (TriangleNode (Fin 4)) := {t₁, t₂, t₃}
  have h1 := selectionOfTriangles_satisfiesC1 K
  have h2 : (selectionOfTriangles K).SatisfiesC2 := by
    rw [Selection.satisfiesC2_def]
    intro e
    rw [selectionOfTriangles_incidentTriangleSum, selectionOfTriangles_y]
    have hle2 : (K.filter (fun t ↦ IsIncident t e)).card ≤ 2 := by
      by_contra hgt
      have hcard3 : (K.filter (fun t ↦ IsIncident t e)).card = 3 := by
        have hleK : (K.filter (fun t ↦ IsIncident t e)).card ≤ K.card := Finset.card_filter_le _ _
        have hK3 : K.card ≤ 3 := by
          calc K.card ≤ ({t₂, t₃} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        omega
      have hK_eq : K.filter (fun t ↦ IsIncident t e) = K := by
        refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
        have hK3 : K.card ≤ 3 := by
          calc K.card ≤ ({t₂, t₃} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
        omega
      have hall : ∀ t ∈ K, e.1 ⊆ t.1 := fun t ht ↦ by
        have ht' : t ∈ K.filter (fun t ↦ IsIncident t e) := hK_eq.symm ▸ ht
        exact (isIncident_iff t e).mp (Finset.mem_filter.mp ht').2
      have he_sub : e.1 ⊆ ({0} : Finset (Fin 4)) := by
        intro x hx
        have hx1 := hall t₁ (by simp [K]) hx
        have hx2 := hall t₂ (by simp [K]) hx
        have hx3 := hall t₃ (by simp [K]) hx
        fin_cases x <;> simp [t₁, t₂, t₃] at hx1 hx2 hx3 ⊢
      have := Finset.card_le_card he_sub
      rw [e.2, Finset.card_singleton] at this
      omega
    split_ifs with h
    · rcases h with ⟨t, ht, hinc⟩
      have hpos : 1 ≤ (K.filter (fun t ↦ IsIncident t e)).card :=
        Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hinc⟩⟩
      omega
    · have h0 : (K.filter (fun t ↦ IsIncident t e)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hinc
        exact h ⟨t, ht, hinc⟩
      omega
  have hKv : ((selectionOfTriangles K).selectedTrianglesThrough (0 : Fin 4)).card = 3 := by
    have heq : (selectionOfTriangles K).selectedTrianglesThrough (0 : Fin 4) = K := by
      ext t
      simp only [Selection.mem_selectedTrianglesThrough, selectionOfTriangles_x]
      constructor
      · intro h; by_contra hnot; simp [hnot] at h
      · intro ht
        simp only [ht, ↓reduceIte, true_and]
        simp only [K, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> simp [t₁, t₂, t₃]
    rw [heq]
    have h12 : t₁ ≠ t₂ := fun h ↦ by
      have hm : (1 : Fin 4) ∈ t₂.1 := by rw [← h]; simp [t₁]
      simp [t₂] at hm
    have h13 : t₁ ≠ t₃ := fun h ↦ by
      have hm : (2 : Fin 4) ∈ t₃.1 := by rw [← h]; simp [t₁]
      simp [t₃] at hm
    have h23 : t₂ ≠ t₃ := fun h ↦ by
      have hm : (2 : Fin 4) ∈ t₃.1 := by rw [← h]; simp [t₂]
      simp [t₃] at hm
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hYv : ((selectionOfTriangles K).selectedEdgesThrough (0 : Fin 4)).card = 3 := by
    let e₁ := mkEdgeNode (0 : Fin 4) 1 (by decide)
    let e₂ := mkEdgeNode (0 : Fin 4) 2 (by decide)
    let e₃ := mkEdgeNode (0 : Fin 4) 3 (by decide)
    have heq : (selectionOfTriangles K).selectedEdgesThrough (0 : Fin 4) = {e₁, e₂, e₃} := by
      ext e
      simp only [Selection.mem_selectedEdgesThrough, ← Selection.mem_selectedEdges,
        mem_selectionOfTriangles_selectedEdges, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h0⟩
        have her : (e.1.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, e.2]
        rcases Finset.card_eq_one.mp her with ⟨u, hu⟩
        have hu_mem : u ∈ e.1.erase 0 := by rw [hu]; exact Finset.mem_singleton_self u
        have hu_ne : u ≠ 0 := Finset.ne_of_mem_erase hu_mem
        have he_eq : e.1 = {0, u} := by
          have := Finset.insert_erase h0
          rw [hu] at this
          exact this.symm
        fin_cases u
        · exact False.elim (hu_ne rfl)
        · exact Or.inl (Subtype.ext (by simpa [e₁] using he_eq))
        · exact Or.inr (Or.inl (Subtype.ext (by simpa [e₂] using he_eq)))
        · exact Or.inr (Or.inr (Subtype.ext (by simpa [e₃] using he_eq)))
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨t₁, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₁, t₁] at hx ⊢; tauto⟩, by simp [e₁]⟩
        · exact ⟨⟨t₁, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₂, t₁] at hx ⊢; tauto⟩, by simp [e₂]⟩
        · exact ⟨⟨t₂, by simp [K],
            by rw [isIncident_iff]; intro x hx; simp [e₃, t₂] at hx ⊢; tauto⟩, by simp [e₃]⟩
    rw [heq]
    have hne : ∀ (a b : Fin 4) (ha : (0 : Fin 4) ≠ a) (hb : (0 : Fin 4) ≠ b),
        a ≠ b → mkEdgeNode 0 a ha ≠ mkEdgeNode 0 b hb := by
      intro a b ha hb hab h
      have hm : a ∈ (mkEdgeNode 0 b hb).1 := by rw [← h]; simp
      simp only [mkEdgeNode_val, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1
      · exact ha h0.symm
      · exact hab h1
    have h12 : e₁ ≠ e₂ := hne 1 2 _ _ (by decide)
    have h13 : e₁ ≠ e₃ := hne 1 3 _ _ (by decide)
    have h23 : e₂ ≠ e₃ := hne 2 3 _ _ (by decide)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hcard :
      ((selectionOfTriangles K).selectedEdgesThrough (0 : Fin 4)).card =
        ((selectionOfTriangles K).selectedTrianglesThrough (0 : Fin 4)).card := by
    rw [hYv, hKv]
  exact ⟨selectionOfTriangles K, 0, h1, h2, localEulerChar_eq_zero_of_closedFan h1 hcard,
    not_satisfiesC5_of_closedFan h1 hcard⟩

end AnomalyBenchmarks

/-! ### 5. Canonical Mathlib `SimpleGraph.cycleGraph` and `Walk.IsHamiltonianCycle` Bridge -/

section HamiltonianBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a vertex set with $|V| \ge 3$, an edge set $C \subseteq \binom{V}{2}$ is a Hamiltonian cycle
if and only if it is induced by an equivalence $\sigma : \mathrm{Fin}\ |V| \simeq V$. -/
theorem isHamiltonianCycle_iff_exists_equiv (hn : 3 ≤ Fintype.card V) (C : Finset (EdgeNode V)) :
    IsHamiltonianCycle C ↔
      ∃ σ : Fin (Fintype.card V) ≃ V, C = cycleEdgesOfInj hn σ σ.injective := by
  rw [isHamiltonianCycle_def, isCycleOn_def]
  constructor
  · rintro ⟨m, hm, σ, hσ, himg, rfl⟩
    have hm_card : m = Fintype.card V := by
      have h1 : (Finset.univ.image σ).card = m := by
        rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]
      rw [himg, Finset.card_univ] at h1
      exact h1.symm
    subst hm_card
    have hsurj : Function.Surjective σ := by
      intro v
      have hv : v ∈ Finset.univ.image σ := by rw [himg]; exact Finset.mem_univ v
      rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    exact ⟨Equiv.ofBijective σ ⟨hσ, hsurj⟩, rfl⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨Fintype.card V, hn, σ, σ.injective, ?_, rfl⟩
    rw [Finset.eq_univ_iff_forall]
    intro v
    exact Finset.mem_image.mpr ⟨σ.symm v, Finset.mem_univ _, σ.apply_symm_apply v⟩

private lemma cycleGraph_adj_iff_cycleStep {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = cycleStep hn i ∨ i = cycleStep hn j := by
  rw [SimpleGraph.cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (b - a).val = 1 ↔ b = cycleStep hn a := by
    intro a b
    have hval : (b - a).val = (n - a.val + b.val) % n := Fin.val_sub b a
    rw [hval, Fin.ext_iff, cycleStep_val]
    have ha := a.2
    have hb := b.2
    constructor
    · intro h
      by_cases hab : a.val + 1 < n
      · rw [Nat.mod_eq_of_lt hab]
        by_cases hlt : b.val < a.val
        · rw [Nat.mod_eq_of_lt (by omega)] at h
          omega
        · have heq : n - a.val + b.val = (b.val - a.val) + n := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
      · have han : a.val + 1 = n := by omega
        rw [han, Nat.mod_self]
        by_cases hb0 : b.val = 0
        · exact hb0
        · have heq : n - a.val + b.val = b.val + 1 := by omega
          rw [heq] at h
          by_cases hlt : b.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at h; omega
          · have hbn : b.val + 1 = n := by omega
            rw [hbn, Nat.mod_self] at h; omega
    · intro h
      by_cases hab : a.val + 1 < n
      · rw [Nat.mod_eq_of_lt hab] at h
        have heq : n - a.val + b.val = 1 + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have han : a.val + 1 = n := by omega
        rw [han, Nat.mod_self] at h
        have heq : n - a.val + b.val = 1 := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [hsub j i, hsub i j, or_comm]

/-- For any bijection $\sigma : \mathrm{Fin}\ |V| \simeq V$ with $|V| \ge 3$, the graph
`edgeSetGraph (cycleEdgesOfInj hn σ σ.injective)` is isomorphic to Mathlib's canonical
`SimpleGraph.cycleGraph (Fintype.card V)`. -/
def edgeSetGraphCycleIso (hn : 3 ≤ Fintype.card V) (σ : Fin (Fintype.card V) ≃ V) :
    edgeSetGraph (cycleEdgesOfInj hn σ σ.injective) ≃g SimpleGraph.cycleGraph (Fintype.card V) where
  toEquiv := σ.symm
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.cycleGraph (Fintype.card V)).Adj (σ.symm u) (σ.symm v) ↔
      (edgeSetGraph (cycleEdgesOfInj hn σ σ.injective)).Adj u v
    rw [cycleGraph_adj_iff_cycleStep hn, edgeSetGraph_adj_iff, cycleEdgesOfInj_def]
    constructor
    · rintro (hv | hu)
      · have hne : u ≠ v := by
          intro h; subst h; exact cycleStep_ne_self hn (σ.symm u) hv.symm
        refine ⟨hne, Finset.mem_image.mpr ⟨σ.symm u, Finset.mem_univ _, ?_⟩⟩
        ext x; simp [← hv]
      · have hne : u ≠ v := by
          intro h; subst h; exact cycleStep_ne_self hn (σ.symm u) hu.symm
        refine ⟨hne, Finset.mem_image.mpr ⟨σ.symm v, Finset.mem_univ _, ?_⟩⟩
        ext x; simp [← hu, or_comm]
    · rintro ⟨hne, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
      have hset : ({σ k, σ (cycleStep hn k)} : Finset V) = {u, v} := by
        simpa using congrArg Subtype.val hk
      have hu_mem : u ∈ ({σ k, σ (cycleStep hn k)} : Finset V) := by rw [hset]; simp
      have hv_mem : v ∈ ({σ k, σ (cycleStep hn k)} : Finset V) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
      rcases hu_mem with rfl | rfl <;> rcases hv_mem with rfl | rfl
      · exact False.elim (hne rfl)
      · left; simp
      · right; simp
      · exact False.elim (hne rfl)

/-- Canonical Mathlib characterization: for $|V| \ge 3$, an edge set $C \subseteq \binom{V}{2}$ is
a Hamiltonian cycle if and only if its primal graph `edgeSetGraph C` is isomorphic to Mathlib's
`SimpleGraph.cycleGraph (Fintype.card V)`. -/
theorem isHamiltonianCycle_iff_nonempty_iso_cycleGraph (hn : 3 ≤ Fintype.card V)
    (C : Finset (EdgeNode V)) :
    IsHamiltonianCycle C ↔
      Nonempty (edgeSetGraph C ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  rw [isHamiltonianCycle_iff_exists_equiv hn]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨edgeSetGraphCycleIso hn σ⟩
  · rintro ⟨e⟩
    refine ⟨e.symm.toEquiv, ?_⟩
    ext ed
    rcases Finset.card_eq_two.mp ed.2 with ⟨u, v, huv, hed⟩
    have hed_eq : ed = mkEdgeNode u v huv := Subtype.ext (by simpa using hed)
    rw [hed_eq]
    have hadj_C : mkEdgeNode u v huv ∈ C ↔ (edgeSetGraph C).Adj u v := by
      rw [edgeSetGraph_adj_iff]
      exact ⟨fun h ↦ ⟨huv, h⟩, fun ⟨_, h⟩ ↦ h⟩
    have hadj_cyc :
        mkEdgeNode u v huv ∈ cycleEdgesOfInj hn e.symm.toEquiv e.symm.toEquiv.injective ↔
          (edgeSetGraph (cycleEdgesOfInj hn e.symm.toEquiv e.symm.toEquiv.injective)).Adj u v := by
      rw [edgeSetGraph_adj_iff]
      exact ⟨fun h ↦ ⟨huv, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [hadj_C, hadj_cyc, ← (edgeSetGraphCycleIso hn e.symm.toEquiv).map_rel_iff,
      ← e.map_rel_iff]
    rfl

/-- Every Hamiltonian cycle edge set $C$ determines a Hamiltonian simple graph `edgeSetGraph C` in
Mathlib's sense (`SimpleGraph.IsHamiltonian`). -/
theorem IsHamiltonianCycle.isHamiltonian_edgeSetGraph {C : Finset (EdgeNode V)}
    (hn : 3 ≤ Fintype.card V) (hC : IsHamiltonianCycle C) :
    (edgeSetGraph C).IsHamiltonian := by
  rcases (isHamiltonianCycle_iff_nonempty_iso_cycleGraph hn C).mp hC with ⟨e⟩
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hn]
  exact ⟨e.symm.toCopy⟩

/-- Every Hamiltonian cycle edge set $C$ carries a Mathlib `SimpleGraph.Walk.IsHamiltonianCycle`
on `edgeSetGraph C`. -/
theorem IsHamiltonianCycle.exists_walk_isHamiltonianCycle {C : Finset (EdgeNode V)}
    (hn : 3 ≤ Fintype.card V) (hC : IsHamiltonianCycle C) :
    ∃ (v : V) (p : (edgeSetGraph C).Walk v v), p.IsHamiltonianCycle := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  exact ⟨Classical.arbitrary V,
    (hC.isHamiltonian_edgeSetGraph hn).exists_isHamiltonianCycle (Classical.arbitrary V)⟩

end HamiltonianBridge

end Papers.arxiv_2602_05773
end
