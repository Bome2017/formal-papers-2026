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

public import Papers.arxiv_2610_26912.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Characterization of $V^-(G)$ and $V^+(G)$ and the Exchange Parameter

Sections 2.2 and 2.3 (through Theorem 2.10) from Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Private edges and $V^-(G)$**: `vePrivateEdges`, `incidentEdges`,
  `insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus` (Observation 2.3),
  `mem_veRemoveMinus_iff_exists_vePrivateEdges` (Theorem 2.4),
  `veRemoveMinus_eq_univ_iff` (Corollary 2.5),
  `veRemoveMinus_eq_veFreeMinus`, `mem_veBadVertices_deleteVertex_of_mem_veRemoveMinus`,
  `mem_veFixedVertices_deleteVertex_of_mem_veRemoveMinus` (Proposition 2.6).
- **Properties of $V^+(G)$ and the exchange parameter**:
  `isVertexEdgeDominatingSet_deleteVertex_of_notMem` (Observation 2.7),
  `veRemovePlus_subset_veFixedVertices` (Proposition 2.8),
  `veFreeVertices_eq_veFreeMinus_union_veFreeZero`,
  `exists_adj_notMem_of_mem_minVertexEdgeDominatingSets`, `veExchangeNumber`,
  `exists_finset_card_eq_veExchangeNumber`, `veExchangeNumber_le_card_sdiff`,
  `deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat`,
  `deleteVertex_vertexEdgeDominationNumber_eq_sub_one_add_inf_exchange`
  (Lemma 2.9),
  `mem_veRemovePlus_iff_exists_exchange` (Theorem 2.10).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 2.2 (`lines 310–394`): Observation 2.3, Theorem 2.4,
  Corollary 2.5, Proposition 2.6.
- Section 2.3 (`lines 395–541`): Observation 2.7, Proposition 2.8, Lemma 2.9, Theorem 2.10.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

/-! ### 1. Private Edges and Characterization of $V^-(G)$ (Section 2.2) -/

section PrivateEdgesAndMinus

variable {V : Type*}

/-- The set $pe_G[v, S]$ of **private edges** of `v` with respect to `S` in `G`: edges of `G`
that are $ve$-dominated by `v` and by no vertex in $S \setminus \{v\}$. -/
def vePrivateEdges (G : SimpleGraph V) (v : V) (S : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | G.VertexEdgeDominatesEdge v e ∧
    ∀ u ∈ S \ {v}, ¬ G.VertexEdgeDominatesEdge u e}

/-- The set of edges of `G` incident with vertex `v`: $\{uv : u \in N_G(v)\}$. -/
def incidentEdges (G : SimpleGraph V) (v : V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | v ∈ e}

@[simp, grind =]
lemma mem_vePrivateEdges {G : SimpleGraph V} {v : V} {S : Set V} {e : Sym2 V} :
    e ∈ vePrivateEdges G v S ↔
      e ∈ G.edgeSet ∧ G.VertexEdgeDominatesEdge v e ∧
        ∀ u ∈ S \ {v}, ¬ G.VertexEdgeDominatesEdge u e :=
  Iff.rfl

@[simp, grind =]
lemma mem_incidentEdges {G : SimpleGraph V} {v : V} {e : Sym2 V} :
    e ∈ incidentEdges G v ↔ e ∈ G.edgeSet ∧ v ∈ e :=
  Iff.rfl

lemma mk_mem_vePrivateEdges_iff {G : SimpleGraph V} {v x y : V} {S : Set V} :
    s(x, y) ∈ vePrivateEdges G v S ↔
      G.Adj x y ∧ G.VertexEdgeDominates v x y ∧
        ∀ u ∈ S \ {v}, ¬ G.VertexEdgeDominates u x y :=
  Iff.rfl

lemma mk_mem_incidentEdges_iff {G : SimpleGraph V} {v x y : V} :
    s(x, y) ∈ incidentEdges G v ↔ G.Adj x y ∧ (v = x ∨ v = y) := by
  simp [incidentEdges, Sym2.mem_iff]

/-- **Observation 2.3**: If $v \in V^-(G)$, then for every
$S \in \mathcal{S}(G - v)$ and every $u \in N_G[v]$, $S \cup \{u\} \in \mathcal{S}(G)$. -/
theorem insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} (hv : v ∈ veRemoveMinus G)
    {S : Finset {w : V // w ≠ v}} (hS : S ∈ (G.deleteVertex v).minVertexEdgeDominatingSets)
    {u : V} (hu : u ∈ G.closedNeighborSet v) :
    insert u (embedFinsetFromDeleteVertex v S) ∈ G.minVertexEdgeDominatingSets := by
  obtain ⟨hSdom, hScard⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets S).mp hS
  have hsub := deleteVertex_vertexEdgeDominationNumber_eq_sub_one hv
  have hdom : G.IsVertexEdgeDominatingSet
      ((insert u (embedFinsetFromDeleteVertex v S) : Finset V) : Set V) := by
    intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), Or.inl ?_⟩
      rcases (G.mem_closedNeighborSet x u).mp hu with rfl | hadjuv
      · exact G.self_mem_closedNeighborSet u
      · exact (G.mem_closedNeighborSet u x).mpr (Or.inr hadjuv.symm)
    · by_cases hyv : y = v
      · subst hyv
        refine ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u _), Or.inr ?_⟩
        rcases (G.mem_closedNeighborSet y u).mp hu with rfl | hadjuv
        · exact G.self_mem_closedNeighborSet u
        · exact (G.mem_closedNeighborSet u y).mpr (Or.inr hadjuv.symm)
      · obtain ⟨w, hwS, hdomw⟩ := hSdom (x := ⟨x, hxv⟩) (y := ⟨y, hyv⟩) hadj
        refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (mem_embedFinsetFromDeleteVertex.mpr ⟨w.2, hwS⟩)), ?_⟩
        rcases hdomw with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)
  have hle1 := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom
  have hle2 : (insert u (embedFinsetFromDeleteVertex v S)).card ≤ S.card + 1 :=
    (Finset.card_insert_le _ _).trans (by simp)
  rw [G.mem_minVertexEdgeDominatingSets]
  exact ⟨hdom, by omega⟩

/-- **Theorem 2.4**: Let $G$ be a graph and $v \in V(G)$. Then $v \in V^-(G)$
if and only if there exists a $\gamma_{ve}(G)$-set $S$ with $v \in S$ such that
$\emptyset \ne pe_G[v, S] \subseteq \{uv : u \in N_G(v)\}$. -/
theorem mem_veRemoveMinus_iff_exists_vePrivateEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    v ∈ veRemoveMinus G ↔
      ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S ∧
        (vePrivateEdges G v (S : Set V)).Nonempty ∧
        vePrivateEdges G v (S : Set V) ⊆ incidentEdges G v := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨S', hS'⟩ := (G.deleteVertex v).minVertexEdgeDominatingSets_nonempty
    let S : Finset V := insert v (embedFinsetFromDeleteVertex v S')
    have hS : S ∈ G.minVertexEdgeDominatingSets :=
      insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus hv hS'
        (G.self_mem_closedNeighborSet v)
    have hvS : v ∈ S := Finset.mem_insert_self v _
    have hne : (vePrivateEdges G v (S : Set V)).Nonempty := by
      by_contra! hemp
      have hS'G : G.IsVertexEdgeDominatingSet
          ((embedFinsetFromDeleteVertex v S' : Finset V) : Set V) := by
        intro x y hadj
        obtain ⟨hSdom, _⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
        obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
        by_cases hwv : w = v
        · subst hwv
          have hnotpe : s(x, y) ∉ vePrivateEdges G w (S : Set V) := by
            rw [hemp]; exact Set.notMem_empty _
          rw [mk_mem_vePrivateEdges_iff] at hnotpe
          push Not at hnotpe
          obtain ⟨u, huS, hdomu⟩ := hnotpe hadj hdomw
          refine ⟨u, Finset.mem_coe.mpr ?_, hdomu⟩
          have huS' : u ∈ embedFinsetFromDeleteVertex w S' := by
            simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, S,
              Finset.mem_insert] at huS
            exact huS.1.resolve_left huS.2
          exact huS'
        · refine ⟨w, Finset.mem_coe.mpr ?_, hdomw⟩
          have hw' : w ∈ S := Finset.mem_coe.mp hwS
          simpa [S, hwv] using hw'
      have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS'G
      obtain ⟨_, hS'card⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets S').mp hS'
      have hlt : (G.deleteVertex v).vertexEdgeDominationNumber < G.vertexEdgeDominationNumber := hv
      simp only [card_embedFinsetFromDeleteVertex] at hle
      omega
    have hsub : vePrivateEdges G v (S : Set V) ⊆ incidentEdges G v := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mk_mem_vePrivateEdges_iff] at he
        rw [mk_mem_incidentEdges_iff]
        refine ⟨he.1, ?_⟩
        by_contra! hnotinc
        obtain ⟨hS'dom, _⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets S').mp hS'
        obtain ⟨w, hwS', hdomw⟩ :=
          hS'dom (x := ⟨x, Ne.symm hnotinc.1⟩) (y := ⟨y, Ne.symm hnotinc.2⟩) he.1
        have hwmem : w.1 ∈ (S : Set V) \ {v} := by
          simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, S,
            Finset.mem_insert, mem_embedFinsetFromDeleteVertex]
          exact ⟨Or.inr ⟨w.2, hwS'⟩, w.2⟩
        refine he.2.2 w.1 hwmem ?_
        rcases hdomw with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)
    exact ⟨S, hS, hvS, hne, hsub⟩
  · rintro ⟨S, hS, hvS, ⟨e, he⟩, hsub⟩
    obtain ⟨hSdom, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
    have hD : (G.deleteVertex v).IsVertexEdgeDominatingSet
        ((restrictFinsetToDeleteVertex v S : Finset {w : V // w ≠ v}) : Set {w : V // w ≠ v}) := by
      intro x y hadj
      obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
      by_cases hwv : w = v
      · subst hwv
        have hnotinc : s(x.1, y.1) ∉ incidentEdges G w := by
          rw [mk_mem_incidentEdges_iff]
          simp [x.2.symm, y.2.symm]
        have hnotpe : s(x.1, y.1) ∉ vePrivateEdges G w (S : Set V) :=
          fun hpe ↦ hnotinc (hsub hpe)
        rw [mk_mem_vePrivateEdges_iff] at hnotpe
        push Not at hnotpe
        obtain ⟨u, huS, hdomu⟩ := hnotpe hadj hdomw
        obtain ⟨huS', huv⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
        refine ⟨⟨u, huv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr huS'), ?_⟩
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
    rw [mem_veRemoveMinus]
    omega

/-- **Corollary 2.5**: $V(G) = V^-(G)$ if and only if for every
$v \in V(G)$, there exists a $\gamma_{ve}(G)$-set $S$ with $v \in S$ and
$\emptyset \ne pe_G[v, S] \subseteq \{uv : u \in N_G(v)\}$. -/
theorem veRemoveMinus_eq_univ_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    veRemoveMinus G = Set.univ ↔
      ∀ v : V, ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S ∧
        (vePrivateEdges G v (S : Set V)).Nonempty ∧
        vePrivateEdges G v (S : Set V) ⊆ incidentEdges G v := by
  simp only [Set.eq_univ_iff_forall, mem_veRemoveMinus_iff_exists_vePrivateEdges]

/-- **Proposition 2.6**: For every graph $G$:
1. $V^-(G) = V_{\mathrm{free}}^-(G)$;
2. For every $v \in V^-(G)$, $V_{\mathrm{bad}}(G) \cup N_G(v) \subseteq V_{\mathrm{bad}}(G - v)$;
3. For every $v \in V^-(G)$, $V_{\mathrm{fix}}(G) \subseteq V_{\mathrm{fix}}(G - v)$. -/
theorem veRemoveMinus_eq_veFreeMinus [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    veRemoveMinus G = veFreeMinus G := by
  refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun _ h ↦ h.2)
  refine ⟨⟨?_, ?_⟩, hv⟩
  · obtain ⟨S, hS, hvS, _, _⟩ := (mem_veRemoveMinus_iff_exists_vePrivateEdges G v).mp hv
    exact ⟨S, hS, hvS⟩
  · have hnotiso : ¬ G.IsIsolated v := fun hiso ↦ by
      have h0 : v ∈ veRemoveZero G := isIsolated_mem_veRemoveZero hiso
      exact Set.disjoint_left.mp (veRemove_pairwiseDisjoint G).1 hv h0
    have hexnb : ∃ u : V, G.Adj v u := by
      by_contra! hno; exact hnotiso hno
    obtain ⟨u, hadj⟩ := hexnb
    obtain ⟨S', hS'⟩ := (G.deleteVertex v).minVertexEdgeDominatingSets_nonempty
    have hucl : u ∈ G.closedNeighborSet v := (G.mem_closedNeighborSet v u).mpr (Or.inr hadj)
    refine ⟨insert u (embedFinsetFromDeleteVertex v S'),
      insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus hv hS' hucl, ?_⟩
    simp [G.ne_of_adj hadj]

/-- **Proposition 2.6(2)**: For every $v \in V^-(G)$ and every
$u \in V_{\mathrm{bad}}(G) \cup N_G(v)$ with $u \ne v$, $u \in V_{\mathrm{bad}}(G - v)$. -/
theorem mem_veBadVertices_deleteVertex_of_mem_veRemoveMinus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ veRemoveMinus G)
    {u : {w : V // w ≠ v}} (hu : u.1 ∈ veBadVertices G ∪ G.neighborSet v) :
    u ∈ veBadVertices (G.deleteVertex v) := by
  intro S hS
  rcases hu with hubad | hunb
  · have hins := insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus hv hS
      (G.self_mem_closedNeighborSet v)
    intro huS
    exact hubad _ hins (Finset.mem_insert_of_mem (mem_embedFinsetFromDeleteVertex.mpr ⟨u.2, huS⟩))
  · intro huS
    obtain ⟨hSdom, hScard⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets S).mp hS
    have hsub := deleteVertex_vertexEdgeDominationNumber_eq_sub_one hv
    have hSG : G.IsVertexEdgeDominatingSet
        ((embedFinsetFromDeleteVertex v S : Finset V) : Set V) := by
      intro x y hadj
      by_cases hxv : x = v
      · subst hxv
        refine ⟨u.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨u.2, huS⟩),
          Or.inl ?_⟩
        exact (G.mem_closedNeighborSet u.1 x).mpr (Or.inr (G.adj_symm hunb))
      · by_cases hyv : y = v
        · subst hyv
          refine ⟨u.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨u.2, huS⟩),
            Or.inr ?_⟩
          exact (G.mem_closedNeighborSet u.1 y).mpr (Or.inr (G.adj_symm hunb))
        · obtain ⟨w, hwS, hdomw⟩ := hSdom (x := ⟨x, hxv⟩) (y := ⟨y, hyv⟩) hadj
          refine ⟨w.1, Finset.mem_coe.mpr (mem_embedFinsetFromDeleteVertex.mpr ⟨w.2, hwS⟩), ?_⟩
          rcases hdomw with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp hy)
    have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSG
    simp only [card_embedFinsetFromDeleteVertex] at hle
    omega

/-- **Proposition 2.6(3)**: For every $v \in V^-(G)$ and every
$u \in V_{\mathrm{fix}}(G)$, $u \ne v$ and $u \in V_{\mathrm{fix}}(G - v)$. -/
theorem mem_veFixedVertices_deleteVertex_of_mem_veRemoveMinus [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : v ∈ veRemoveMinus G)
    {u : {w : V // w ≠ v}} (hu : u.1 ∈ veFixedVertices G) :
    u ∈ veFixedVertices (G.deleteVertex v) := by
  intro S hS
  have hins := insert_mem_minVertexEdgeDominatingSets_of_mem_veRemoveMinus hv hS
    (G.self_mem_closedNeighborSet v)
  have huins := hu _ hins
  simp only [Finset.mem_insert, mem_embedFinsetFromDeleteVertex] at huins
  rcases huins with huv | ⟨_, huS⟩
  · exact False.elim (u.2 huv)
  · exact huS

end PrivateEdgesAndMinus

/-! ### 2. Properties of $V^+(G)$ and the Exchange Parameter (Section 2.3) -/

section PlusAndExchange

variable {V : Type*}

/-- **Observation 2.7**: Let $S \in \mathcal{S}(G)$ and $v \in V(G) \setminus S$.
Then $S$ (restricted to $V(G) \setminus \{v\}$) is a $ve$-dominating set of $G - v$. -/
theorem isVertexEdgeDominatingSet_deleteVertex_of_notMem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets)
    {v : V} (hv : v ∉ S) :
    (G.deleteVertex v).IsVertexEdgeDominatingSet
      ((restrictFinsetToDeleteVertex v S : Finset {w : V // w ≠ v}) : Set {w : V // w ≠ v}) := by
  obtain ⟨hSdom, _⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  intro x y hadj
  obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
  have hwv : w ≠ v := fun h ↦ hv (h ▸ hwS)
  refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr
    (mem_restrictFinsetToDeleteVertex.mpr (Finset.mem_coe.mp hwS)), ?_⟩
  rcases hdomw with hx | hy
  · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
  · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)

/-- **Proposition 2.8**: If $v \in V^+(G)$, then $v \in V_{\mathrm{fix}}(G)$. -/
theorem veRemovePlus_subset_veFixedVertices [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    veRemovePlus G ⊆ veFixedVertices G := by
  intro v hv
  by_contra hnotfix
  rw [mem_veFixedVertices] at hnotfix
  push Not at hnotfix
  obtain ⟨S, hS, hvS⟩ := hnotfix
  have hD := isVertexEdgeDominatingSet_deleteVertex_of_notMem hS hvS
  have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hD
  have hrcard := card_restrictFinsetToDeleteVertex_of_notMem (v := v) hvS
  obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hgt : G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber := hv
  omega

/-- Consequence of Proposition 2.8: $V_{\mathrm{free}}(G) = V_{\mathrm{free}}^-(G) \cup
V_{\mathrm{free}}^0(G)$. -/
theorem veFreeVertices_eq_veFreeMinus_union_veFreeZero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    veFreeVertices G = veFreeMinus G ∪ veFreeZero G := by
  ext v
  simp only [Set.mem_union, mem_veFreeMinus, mem_veFreeZero]
  refine ⟨fun hfree ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
  have hvuniv : v ∈ veRemoveMinus G ∪ veRemoveZero G ∪ veRemovePlus G := by
    rw [veRemove_union_eq_univ]; exact Set.mem_univ v
  rcases hvuniv with (hmin | hzero) | hplus
  · exact Or.inl ⟨hfree, hmin⟩
  · exact Or.inr ⟨hfree, hzero⟩
  · exfalso
    have hfix := veRemovePlus_subset_veFixedVertices G hplus
    exact Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint G).1 hfix hfree

/-- Every vertex in a minimum $ve$-dominating set $S$ has at least one neighbor outside $S$
(otherwise $S \setminus \{u\}$ already $ve$-dominates $G$). -/
theorem exists_adj_notMem_of_mem_minVertexEdgeDominatingSets [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets)
    {u : V} (hu : u ∈ S) :
    ∃ y : V, G.Adj u y ∧ y ∉ S := by
  classical
  by_contra! hno
  obtain ⟨hSdom, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hSerase : G.IsVertexEdgeDominatingSet ((S.erase u : Finset V) : Set V) := by
    intro x y hadj
    obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
    by_cases hwu : w = u
    · subst hwu
      rcases hdomw with hx | hy
      · rcases (G.mem_closedNeighborSet w x).mp hx with rfl | hadjwx
        · have hyS : y ∈ S := hno y hadj
          have hyne : y ≠ x := G.ne_of_adj hadj.symm
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyne, hyS⟩),
            G.vertexEdgeDominates_self_right x y⟩
        · have hxS : x ∈ S := hno x hadjwx
          have hxne : x ≠ w := G.ne_of_adj hadjwx.symm
          exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxne, hxS⟩),
            G.vertexEdgeDominates_self_left x y⟩
      · rcases (G.mem_closedNeighborSet w y).mp hy with rfl | hadjwy
        · have hxS : x ∈ S := hno x hadj.symm
          have hxne : x ≠ y := G.ne_of_adj hadj
          exact ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxne, hxS⟩),
            G.vertexEdgeDominates_self_left x y⟩
        · have hyS : y ∈ S := hno y hadjwy
          have hyne : y ≠ w := G.ne_of_adj hadjwy.symm
          exact ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyne, hyS⟩),
            G.vertexEdgeDominates_self_right x y⟩
    · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hwu, Finset.mem_coe.mp hwS⟩), hdomw⟩
  have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSerase
  have herasecard : (S.erase u).card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hu]
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨u, hu⟩
    omega
  omega

/-- The **exchange number** $\rho_S(v, R)$ of `v` with respect to $S$ and
$R \subseteq S \setminus \{v\}$: the minimum cardinality of a set $X \subseteq V(G) \setminus S$
such that $(S \setminus (R \cup \{v\})) \cup X$ $ve$-dominates $G - v$. -/
noncomputable def veExchangeNumber [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) (R : Finset V) : ℕ :=
  sInf {k : ℕ | ∃ X : Finset V, (X : Set V) ⊆ (S : Set V)ᶜ ∧
    (G.deleteVertex v).IsVertexEdgeDominatingSet
      ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) : Finset {w : V // w ≠ v}) :
        Set {w : V // w ≠ v}) ∧
    X.card = k}

lemma veExchangeNumber_le_of_isVertexEdgeDominatingSet [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {v : V} {R X : Finset V}
    (hXsub : (X : Set V) ⊆ (S : Set V)ᶜ)
    (hXdom : (G.deleteVertex v).IsVertexEdgeDominatingSet
      ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) : Finset {w : V // w ≠ v}) :
        Set {w : V // w ≠ v})) :
    veExchangeNumber G S v R ≤ X.card :=
  Nat.sInf_le ⟨X, hXsub, hXdom, rfl⟩

/-- Feasibility of $X = V(G) \setminus S$: when $S \in \mathcal{S}(G)$ and $v \in S$,
$V(G) \setminus S$ $ve$-dominates $G - v$, so $\rho_S(v, R) \le |V(G) \setminus S|$ and an
attaining set $X$ always exists. -/
theorem exists_finset_card_eq_veExchangeNumber [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets)
    {v : V} (hv : v ∈ S) (R : Finset V) :
    ∃ X : Finset V, (X : Set V) ⊆ (S : Set V)ᶜ ∧
      (G.deleteVertex v).IsVertexEdgeDominatingSet
        ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) : Finset {w : V // w ≠ v}) :
          Set {w : V // w ≠ v}) ∧
      X.card = veExchangeNumber G S v R := by
  have huniv_dom : (G.deleteVertex v).IsVertexEdgeDominatingSet
      ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ (Finset.univ \ S)) :
        Finset {w : V // w ≠ v}) : Set {w : V // w ≠ v}) := by
    intro x y hadj
    by_cases hxS : x.1 ∈ S
    · obtain ⟨z, hadjxz, hzS⟩ := exists_adj_notMem_of_mem_minVertexEdgeDominatingSets hS hxS
      have hzv : z ≠ v := fun h ↦ hzS (h ▸ hv)
      refine ⟨⟨z, hzv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr ?_), ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
      · exact (G.deleteVertex v).vertexEdgeDominates_of_adj_left hadjxz.symm
    · refine ⟨x, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr ?_),
        (G.deleteVertex v).vertexEdgeDominates_self_left x y⟩
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, hxS⟩)
  have hsub : ((Finset.univ \ S : Finset V) : Set V) ⊆ (S : Set V)ᶜ := by
    intro x hx
    simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and] at hx
    exact hx
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ X : Finset V, (X : Set V) ⊆ (S : Set V)ᶜ ∧
      (G.deleteVertex v).IsVertexEdgeDominatingSet
        ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) : Finset {w : V // w ≠ v}) :
          Set {w : V // w ≠ v}) ∧
      X.card = k})
    ⟨(Finset.univ \ S).card, Finset.univ \ S, hsub, huniv_dom, rfl⟩

/-- Upper bound `ρ_S(v, R) ≤ |V(G) \ S|` (equation before Lemma 2.9). -/
theorem veExchangeNumber_le_card_sdiff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets)
    {v : V} (hv : v ∈ S) (R : Finset V) :
    veExchangeNumber G S v R ≤ (Finset.univ \ S).card := by
  obtain ⟨X, hXsub, _, hXcard⟩ := exists_finset_card_eq_veExchangeNumber hS hv R
  rw [← hXcard]
  have hXle : X ⊆ Finset.univ \ S := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hXsub (Finset.mem_coe.mpr hx)⟩
  exact Finset.card_le_card hXle

/-- **Lemma 2.9 (Natural-number form)**: For any graph $G$, vertex
$v \in V(G)$, and $\gamma_{ve}(G)$-set $S$ containing $v$,
$\gamma_{ve}(G - v) = \min_{R \subseteq S \setminus \{v\}}
(|(S \setminus \{v\}) \setminus R| + \rho_S(v, R))$. -/
theorem deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets)
    {v : V} (hv : v ∈ S) :
    (G.deleteVertex v).vertexEdgeDominationNumber =
      (S.erase v).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff ⟨∅, Finset.empty_mem_powerset _⟩]
    intro R hR
    obtain ⟨X, hXsub, hXdom, hXcard⟩ := exists_finset_card_eq_veExchangeNumber hS hv R
    let D := restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X)
    have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hXdom
    have hnotmem : v ∉ (S \ (R ∪ {v})) ∪ X := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, not_or, not_and]
      refine ⟨fun _ _ h ↦ h trivial, fun hvX ↦ ?_⟩
      exact hXsub (Finset.mem_coe.mpr hvX) (Finset.mem_coe.mpr hv)
    have hDcard : D.card = ((S \ (R ∪ {v})) ∪ X).card :=
      card_restrictFinsetToDeleteVertex_of_notMem hnotmem
    have hdisj : Disjoint (S \ (R ∪ {v})) X := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      hXsub (Finset.mem_coe.mpr hx2) (Finset.mem_coe.mpr (Finset.mem_sdiff.mp hx1).1)
    have hsdiff_eq : S \ (R ∪ {v}) = (S.erase v) \ R := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or, Finset.mem_erase]
      tauto
    rw [hDcard, Finset.card_union_of_disjoint hdisj, hsdiff_eq, hXcard] at hle
    exact hle
  · obtain ⟨D, hDdom, hDcard⟩ := (G.deleteVertex v).exists_isVertexEdgeDominatingSet_card_eq
    let D' : Finset V := embedFinsetFromDeleteVertex v D
    let R : Finset V := (S.erase v) \ D'
    let X : Finset V := D' \ S
    have hRmem : R ∈ (S.erase v).powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
    have hXsub : (X : Set V) ⊆ (S : Set V)ᶜ := by
      intro x hx
      simp only [X, Finset.coe_sdiff, Set.mem_sdiff] at hx
      exact hx.2
    have hDeq : D = restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) := by
      ext w
      simp only [mem_restrictFinsetToDeleteVertex, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_erase, D', R, X, mem_embedFinsetFromDeleteVertex]
      refine ⟨fun hwD ↦ ?_, ?_⟩
      · by_cases hwS : w.1 ∈ S
        · exact Or.inl ⟨hwS, fun h ↦ h.elim (fun hR ↦ hR.2 ⟨w.2, hwD⟩) w.2⟩
        · exact Or.inr ⟨⟨w.2, hwD⟩, hwS⟩
      · rintro (⟨hwS, hnot⟩ | ⟨⟨_, hwD⟩, _⟩)
        · by_contra hwD
          exact hnot (Or.inl ⟨⟨w.2, hwS⟩, fun ⟨_, hwD'⟩ ↦ hwD hwD'⟩)
        · exact hwD
    have hXdom : (G.deleteVertex v).IsVertexEdgeDominatingSet
        ((restrictFinsetToDeleteVertex v ((S \ (R ∪ {v})) ∪ X) : Finset {w : V // w ≠ v}) :
          Set {w : V // w ≠ v}) := by
      rw [← hDeq]; exact hDdom
    have hXle := veExchangeNumber_le_of_isVertexEdgeDominatingSet (R := R) hXsub hXdom
    have hD'split : D' = ((S.erase v) \ R) ∪ X := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, R, X, D',
        mem_embedFinsetFromDeleteVertex]
      refine ⟨fun ⟨hxv, hxD⟩ ↦ ?_, ?_⟩
      · by_cases hxS : x ∈ S
        · exact Or.inl ⟨⟨hxv, hxS⟩, fun h ↦ h.2 ⟨hxv, hxD⟩⟩
        · exact Or.inr ⟨⟨hxv, hxD⟩, hxS⟩
      · rintro (⟨⟨hxv, hxS⟩, hnot⟩ | ⟨⟨hxv, hxD⟩, _⟩)
        · by_contra hno
          exact hnot ⟨⟨hxv, hxS⟩, hno⟩
        · exact ⟨hxv, hxD⟩
    have hRXdisj : Disjoint ((S.erase v) \ R) X := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1).1).2
    have hD'card : D'.card = ((S.erase v) \ R).card + X.card := by
      rw [hD'split, Finset.card_union_of_disjoint hRXdisj]
    have hD'D : D'.card = D.card := card_embedFinsetFromDeleteVertex v D
    refine (Finset.inf'_le (f := fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R)
      hRmem).trans ?_
    omega

/-- **Lemma 2.9**: Let $G$ be a graph, $v \in V(G)$, and $S$ be a
$\gamma_{ve}(G)$-set containing $v$. Then
$$
\gamma_{ve}(G - v) = \gamma_{ve}(G) - 1 + \min_{R \subseteq S \setminus \{v\}}
\bigl(\rho_S(v, R) - |R|\bigr).
$$ -/
theorem deleteVertex_vertexEdgeDominationNumber_eq_sub_one_add_inf_exchange
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : S ∈ G.minVertexEdgeDominatingSets) {v : V} (hv : v ∈ S) :
    ((G.deleteVertex v).vertexEdgeDominationNumber : ℤ) =
      (G.vertexEdgeDominationNumber : ℤ) - 1 +
        ((S.erase v).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
          (fun R : Finset V ↦ (veExchangeNumber G S v R : ℤ) - (R.card : ℤ))) := by
  obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hv⟩
  have hnat := deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat hS hv
  have hterm : ∀ R ∈ (S.erase v).powerset,
      (((S.erase v) \ R).card + veExchangeNumber G S v R : ℤ) =
        (G.vertexEdgeDominationNumber : ℤ) - 1 +
          ((veExchangeNumber G S v R : ℤ) - (R.card : ℤ)) := by
    intro R hR
    have hRsub : R ⊆ S.erase v := Finset.mem_powerset.mp hR
    have hsdiff : ((S.erase v) \ R).card + R.card = (S.erase v).card :=
      Finset.card_sdiff_add_card_eq_card hRsub
    omega
  have hcast : (((S.erase v).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R) : ℕ) : ℤ) =
      (S.erase v).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun R : Finset V ↦ (((S.erase v) \ R).card + veExchangeNumber G S v R : ℤ)) := by
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf'_iff ⟨∅, Finset.empty_mem_powerset _⟩]
      intro R hR
      exact Int.ofNat_le.mpr (Finset.inf'_le _ hR)
    · obtain ⟨R₀, hR₀, hmin⟩ := Finset.exists_mem_eq_inf'
        (s := (S.erase v).powerset) ⟨∅, Finset.empty_mem_powerset _⟩
        (fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R)
      rw [hmin]
      exact Finset.inf'_le (f := fun R : Finset V ↦
        (((S.erase v) \ R).card + veExchangeNumber G S v R : ℤ)) hR₀
  rw [hnat, hcast]
  refine le_antisymm ?_ ?_
  · obtain ⟨R₀, hR₀, hmin⟩ := Finset.exists_mem_eq_inf'
      (s := (S.erase v).powerset) ⟨∅, Finset.empty_mem_powerset _⟩
      (fun R : Finset V ↦ (veExchangeNumber G S v R : ℤ) - (R.card : ℤ))
    rw [hmin, ← hterm R₀ hR₀]
    exact Finset.inf'_le (f := fun R : Finset V ↦
      (((S.erase v) \ R).card + veExchangeNumber G S v R : ℤ)) hR₀
  · rw [Finset.le_inf'_iff ⟨∅, Finset.empty_mem_powerset _⟩]
    intro R hR
    rw [hterm R hR]
    exact Int.add_le_add_left (Finset.inf'_le
      (f := fun R : Finset V ↦ (veExchangeNumber G S v R : ℤ) - (R.card : ℤ)) hR) _

/-- **Theorem 2.10**: Let $G$ be a graph and $v \in V(G)$. Then $v \in V^+(G)$
if and only if there exists a $\gamma_{ve}(G)$-set $S$ containing $v$ such that
$\rho_S(v, R) \ge |R| + 2$ for every $R \subseteq S \setminus \{v\}$. -/
theorem mem_veRemovePlus_iff_exists_exchange [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    v ∈ veRemovePlus G ↔
      ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S ∧
        ∀ R ⊆ S.erase v, R.card + 2 ≤ veExchangeNumber G S v R := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨S, hS⟩ := G.minVertexEdgeDominatingSets_nonempty
    have hvS : v ∈ S := veRemovePlus_subset_veFixedVertices G hv S hS
    refine ⟨S, hS, hvS, fun R hRsub ↦ ?_⟩
    have hnat := deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat hS hvS
    have hle : (G.deleteVertex v).vertexEdgeDominationNumber ≤
        ((S.erase v) \ R).card + veExchangeNumber G S v R := by
      rw [hnat]
      exact Finset.inf'_le _ (Finset.mem_powerset.mpr hRsub)
    obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
    have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
    have hsdiff : ((S.erase v) \ R).card + R.card = (S.erase v).card :=
      Finset.card_sdiff_add_card_eq_card hRsub
    have hgt : G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber := hv
    omega
  · rintro ⟨S, hS, hvS, hex⟩
    have hnat := deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat hS hvS
    obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
    have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
    have hle : G.vertexEdgeDominationNumber + 1 ≤
        (G.deleteVertex v).vertexEdgeDominationNumber := by
      rw [hnat, Finset.le_inf'_iff ⟨∅, Finset.empty_mem_powerset _⟩]
      intro R hR
      have hRsub : R ⊆ S.erase v := Finset.mem_powerset.mp hR
      have hsdiff : ((S.erase v) \ R).card + R.card = (S.erase v).card :=
        Finset.card_sdiff_add_card_eq_card hRsub
      have hexR := hex R hRsub
      omega
    rw [mem_veRemovePlus]
    omega

end PlusAndExchange

end Papers.arxiv_2610_26912
