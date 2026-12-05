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
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Characterization of $V^0(G)$ and Counting Bounds on Fixed Vertices

Section 2.4 (`lines 668–935`) from Minhui Li, Shumin Zhang, and Fengming Dong,
*Vertex Removal and Vertex-Edge Domination* (`arXiv:2610.26912v1`).

## Main declarations

- **Finite finset versions of vertex classes**: `veRemoveZeroFinset`, `veRemoveMinusFinset`,
  `veRemovePlusFinset`, `veFixedVerticesFinset`, `veFixedZeroFinset`, with membership
  equivalences and partition cardinality identities.
- **Structure of $V^0(G)$ and Figure 2 example**:
  `veBadVertices_subset_veRemoveZero`, `veRemoveZero_eq_veFixedZero_union_veFreeZero_union_veBad`
  (Observation 2.15), `fig2Graph` (Figure 2) with
  `fig2Graph_minVertexEdgeDominatingSets`, `fig2Graph_deleteVertex_zero_iso_pathGraph`,
  `fig2Graph_deleteVertex_zero_vertexEdgeDominationNumber`, and `zero_mem_veFixedZero_fig2Graph`,
  `mem_veRemoveZero_iff_veBad_or_exists_exchange` (Theorem 2.16), and
  `mem_veFixedVertices_deleteVertex_of_mem_veFixedShift`,
  `mem_veGoodVertices_deleteVertex_of_mem_veFreeZero_union_veBad`,
  `mem_veRemoveMinus_deleteVertex_of_mem_veBad`,
  `notMem_veRemoveMinus_deleteVertex_of_mem_veBad_adj` (Proposition 2.17).
- **Private-edge neighbors and counting bounds**: `privateEdgeNeighbors`,
  `privateEdgeNeighbors_subset_veRemoveZero_sdiff_veFixedZero`,
  `two_le_card_privateEdgeNeighbors`,
  `deleteVertex_vertexEdgeDominationNumber_add_one_le_add_card_privateEdgeNeighbors`,
  `disjoint_privateEdgeNeighbors` (Theorem 2.18),
  `card_veRemoveZero_ge_three_mul_veFixedZero_add_sum`,
  `card_veRemoveZero_ge_three_mul_veFixedZero_add_two_mul_veRemovePlus`,
  `three_mul_card_veFixedVertices_le` (Corollary 2.19),
  `isVeVertexCritical_iff_veRemoveMinus_eq_univ`,
  `isVeVertexCritical_iff_forall_exists_vePrivateEdges` (Corollary 2.20),
  and `starGraph_veRemovePlus_eq_empty_and_veRemoveZero_nonempty` ($K_{1,n}$ non-converse).

## Source correspondence

Corresponds to `VE-domination-LMH-2026-9-15.tex`:
- Section 2.4 (`lines 668–935`):
  Observation 2.15, Figure 2,
  Theorem 2.16, Proposition 2.17,
  Theorem 2.18, Corollary 2.19,
  Corollary 2.20.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_26912

open SimpleGraph

/-! ### 1. Finite Finset Versions of Vertex Partition Classes -/

section FinsetClasses

variable {V : Type*} [Fintype V]

/-- Finite `Finset` version of $V_{\mathrm{fix}}(G)$. -/
noncomputable def veFixedVerticesFinset (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ veFixedVertices G

@[simp, grind =]
lemma mem_veFixedVerticesFinset {G : SimpleGraph V} {v : V} :
    v ∈ veFixedVerticesFinset G ↔ v ∈ veFixedVertices G := by
  classical simp [veFixedVerticesFinset]

variable [DecidableEq V]

/-- Finite `Finset` version of $V^0(G)$. -/
noncomputable def veRemoveZeroFinset (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ veRemoveZero G

/-- Finite `Finset` version of $V^-(G)$. -/
noncomputable def veRemoveMinusFinset (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ veRemoveMinus G

/-- Finite `Finset` version of $V^+(G)$. -/
noncomputable def veRemovePlusFinset (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ veRemovePlus G

/-- Finite `Finset` version of $V_{\mathrm{fix}}^0(G)$. -/
noncomputable def veFixedZeroFinset (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ v ∈ veFixedZero G

@[simp, grind =]
lemma mem_veRemoveZeroFinset {G : SimpleGraph V} {v : V} :
    v ∈ veRemoveZeroFinset G ↔ v ∈ veRemoveZero G := by
  classical simp [veRemoveZeroFinset]

@[simp, grind =]
lemma mem_veRemoveMinusFinset {G : SimpleGraph V} {v : V} :
    v ∈ veRemoveMinusFinset G ↔ v ∈ veRemoveMinus G := by
  classical simp [veRemoveMinusFinset]

@[simp, grind =]
lemma mem_veRemovePlusFinset {G : SimpleGraph V} {v : V} :
    v ∈ veRemovePlusFinset G ↔ v ∈ veRemovePlus G := by
  classical simp [veRemovePlusFinset]

@[simp, grind =]
lemma mem_veFixedZeroFinset {G : SimpleGraph V} {v : V} :
    v ∈ veFixedZeroFinset G ↔ v ∈ veFixedZero G := by
  classical simp [veFixedZeroFinset]

lemma veFixedZeroFinset_subset_veRemoveZeroFinset (G : SimpleGraph V) :
    veFixedZeroFinset G ⊆ veRemoveZeroFinset G := fun _ hv ↦
  mem_veRemoveZeroFinset.mpr (mem_veFixedZero.mp (mem_veFixedZeroFinset.mp hv)).2

lemma veFixedVerticesFinset_eq_union (G : SimpleGraph V) :
    veFixedVerticesFinset G = veFixedZeroFinset G ∪ veRemovePlusFinset G := by
  ext v
  simp only [mem_veFixedVerticesFinset, Finset.mem_union, mem_veFixedZeroFinset,
    mem_veRemovePlusFinset, mem_veFixedZero]
  refine ⟨fun hfix ↦ ?_,
    fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ veRemovePlus_subset_veFixedVertices G h2)⟩
  rcases (Set.ext_iff.mp (veRemove_union_eq_univ G) v).mpr (Set.mem_univ v) with
    (hmin | hzero) | hplus
  · rw [veRemoveMinus_eq_veFreeMinus] at hmin
    exact False.elim (Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint G).1 hfix hmin.1)
  · exact Or.inl ⟨hfix, hzero⟩
  · exact Or.inr hplus

lemma disjoint_veFixedZeroFinset_veRemovePlusFinset (G : SimpleGraph V) :
    Disjoint (veFixedZeroFinset G) (veRemovePlusFinset G) :=
  Finset.disjoint_left.mpr fun _ h0 hplus ↦ Set.disjoint_left.mp
    (veRemove_pairwiseDisjoint G).2.2
    (mem_veFixedZero.mp (mem_veFixedZeroFinset.mp h0)).2 (mem_veRemovePlusFinset.mp hplus)

lemma card_veFixedVerticesFinset_eq (G : SimpleGraph V) :
    (veFixedVerticesFinset G).card =
      (veFixedZeroFinset G).card + (veRemovePlusFinset G).card := by
  rw [veFixedVerticesFinset_eq_union,
    Finset.card_union_of_disjoint (disjoint_veFixedZeroFinset_veRemovePlusFinset G)]

lemma card_veRemove_partition (G : SimpleGraph V) :
    (veRemoveMinusFinset G).card + (veRemoveZeroFinset G).card +
      (veRemovePlusFinset G).card = Fintype.card V := by
  have h12 : Disjoint (veRemoveMinusFinset G) (veRemoveZeroFinset G) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp
      (veRemove_pairwiseDisjoint G).1 (mem_veRemoveMinusFinset.mp h1)
      (mem_veRemoveZeroFinset.mp h2)
  have h123 : Disjoint (veRemoveMinusFinset G ∪ veRemoveZeroFinset G) (veRemovePlusFinset G) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp
        (veRemove_pairwiseDisjoint G).2.1 (mem_veRemoveMinusFinset.mp h1)
        (mem_veRemovePlusFinset.mp h2),
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp
        (veRemove_pairwiseDisjoint G).2.2 (mem_veRemoveZeroFinset.mp h1)
        (mem_veRemovePlusFinset.mp h2)⟩
  have huniv : veRemoveMinusFinset G ∪ veRemoveZeroFinset G ∪ veRemovePlusFinset G =
      Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_veRemoveMinusFinset, mem_veRemoveZeroFinset,
      mem_veRemovePlusFinset, Finset.mem_univ, iff_true]
    simpa using Set.ext_iff.mp (veRemove_union_eq_univ G) v
  rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123, huniv,
    Finset.card_univ]

omit [Fintype V] in
lemma card_restrictFinsetToDeleteVertex_le (v : V) (S : Finset V) :
    (restrictFinsetToDeleteVertex v S).card ≤ S.card := by
  by_cases hv : v ∈ S
  · have := card_restrictFinsetToDeleteVertex_of_mem hv; omega
  · rw [card_restrictFinsetToDeleteVertex_of_notMem hv]

end FinsetClasses

/-! ### 2. Decomposition of $V^0(G)$, Figure 2, and Characterization (Obs. 2.15–Prop. 2.17) -/

section ZeroStructure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every $\gamma_{ve}(G)$-bad vertex belongs to $V^0(G)$. -/
lemma veBadVertices_subset_veRemoveZero (G : SimpleGraph V) :
    veBadVertices G ⊆ veRemoveZero G := by
  intro v hbad
  rcases (Set.ext_iff.mp (veRemove_union_eq_univ G) v).mpr (Set.mem_univ v) with
    (hmin | hzero) | hplus
  · rw [veRemoveMinus_eq_veFreeMinus] at hmin
    exact False.elim
      (Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint G).2.2 hmin.1 hbad)
  · exact hzero
  · exact False.elim (Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint G).2.1
      (veRemovePlus_subset_veFixedVertices G hplus) hbad)

/-- **Observation 2.15**: For every graph $G$,
$V^0(G) = V_{\mathrm{fix}}^0(G) \cup V_{\mathrm{free}}^0(G) \cup V_{\mathrm{bad}}(G)$. -/
theorem veRemoveZero_eq_veFixedZero_union_veFreeZero_union_veBad (G : SimpleGraph V) :
    veRemoveZero G = veFixedZero G ∪ veFreeZero G ∪ veBadVertices G := by
  ext v
  simp only [Set.mem_union, mem_veFixedZero, mem_veFreeZero]
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · rcases (Set.ext_iff.mp (veFixed_union_veFree_union_veBad_eq_univ G) v).mpr (Set.mem_univ v) with
      (hfix | hfree) | hbad
    · exact Or.inl (Or.inl ⟨hfix, hzero⟩)
    · exact Or.inl (Or.inr ⟨hfree, hzero⟩)
    · exact Or.inr hbad
  · rintro ((⟨_, hzero⟩ | ⟨_, hzero⟩) | hbad)
    · exact hzero
    · exact hzero
    · exact veBadVertices_subset_veRemoveZero G hbad

/-- Adjacency predicate for the 6-vertex graph in Figure 2:
vertices `0 = v, 1 = a, 2 = b, 3 = c, 4 = d, 5 = e` and edges `vc, bc, vb, va, bd, ad, ae`. -/
def fig2Adj (x y : Fin 6) : Bool :=
  (x == 0 && y == 3) || (x == 3 && y == 0) || (x == 2 && y == 3) || (x == 3 && y == 2) ||
  (x == 0 && y == 2) || (x == 2 && y == 0) || (x == 0 && y == 1) || (x == 1 && y == 0) ||
  (x == 2 && y == 4) || (x == 4 && y == 2) || (x == 1 && y == 4) || (x == 4 && y == 1) ||
  (x == 1 && y == 5) || (x == 5 && y == 1)

/-- **Figure 2**: A 6-vertex graph with $0 \in V_{\mathrm{fix}}^0(G)$. -/
def fig2Graph : SimpleGraph (Fin 6) where
  Adj x y := fig2Adj x y = true
  symm.symm x y := by fin_cases x <;> fin_cases y <;> decide
  loopless.irrefl x := by fin_cases x <;> decide

instance : DecidableRel fig2Graph.Adj :=
  fun x y ↦ decidable_of_iff (fig2Adj x y = true) Iff.rfl

lemma fig2Graph_vertexEdgeDominationNumber : fig2Graph.vertexEdgeDominationNumber = 1 := by
  have hdom0 : fig2Graph.IsVertexEdgeDominatingSet (({0} : Finset (Fin 6)) : Set (Fin 6)) := by
    decide
  refine le_antisymm
    ((fig2Graph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom0).trans_eq
      (Finset.card_singleton 0)) ?_
  rw [one_le_vertexEdgeDominationNumber_iff]
  intro hbot
  have hadj : fig2Graph.Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

/-- In Figure 2, $\{0\}$ is the unique minimum $ve$-dominating set. -/
theorem fig2Graph_minVertexEdgeDominatingSets :
    fig2Graph.minVertexEdgeDominatingSets = {{0}} := by
  have hdom0 : fig2Graph.IsVertexEdgeDominatingSet (({0} : Finset (Fin 6)) : Set (Fin 6)) := by
    decide
  ext S
  rw [fig2Graph.mem_minVertexEdgeDominatingSets, fig2Graph_vertexEdgeDominationNumber,
    Finset.mem_singleton]
  refine ⟨fun ⟨hS, hcard⟩ ↦ ?_, fun hS ↦ hS ▸ ⟨hdom0, Finset.card_singleton 0⟩⟩
  rw [Finset.card_eq_one] at hcard
  obtain ⟨x, rfl⟩ := hcard
  fin_cases x <;> first | rfl | (exfalso; dsimp at hS; revert hS; decide)

/-- Vertex map sending `{1, 2, 3, 4, 5}` (`{a, b, c, d, e}`) to `Fin 5` along `e-a-d-b-c`. -/
def fig2DelToPath (x : {w : Fin 6 // w ≠ 0}) : Fin 5 :=
  match hx0 : x.1 with
  | 5 => 0
  | 1 => 1
  | 4 => 2
  | 2 => 3
  | 3 => 4
  | 0 => False.elim (x.2 hx0)

/-- Inverse vertex map from `Fin 5` to `V(fig2Graph) \ {0}`. -/
def pathToFig2Del : Fin 5 → {w : Fin 6 // w ≠ 0}
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨3, by decide⟩

lemma fig2DelToPath_adj_iff (a b : {w : Fin 6 // w ≠ 0}) :
    (pathGraph 5).Adj (fig2DelToPath a) (fig2DelToPath b) ↔
      (fig2Graph.deleteVertex 0).Adj a b := by
  rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
  rw [deleteVertex_adj, pathGraph_adj]
  fin_cases x <;> fin_cases y <;> dsimp only at * <;>
    first | exact False.elim (hx rfl) | exact False.elim (hy rfl) |
      simp [fig2DelToPath, fig2Graph, fig2Adj]

/-- In Figure 2, deleting `0` (`v`) yields a graph isomorphic to $P_5$
along the path `5 - 1 - 4 - 2 - 3` (`e - a - d - b - c`). -/
def fig2Graph_deleteVertex_zero_iso_pathGraph :
    (fig2Graph.deleteVertex 0) ≃g pathGraph 5 where
  toFun := fig2DelToPath
  invFun := pathToFig2Del
  left_inv := by
    rintro ⟨x, hx⟩
    fin_cases x <;> dsimp only at * <;> first | exact False.elim (hx rfl) | rfl
  right_inv := by intro i; fin_cases i <;> dsimp only <;> rfl
  map_rel_iff' := @fig2DelToPath_adj_iff

/-- In Figure 2, $\gamma_{ve}(G - v) = 1$. -/
theorem fig2Graph_deleteVertex_zero_vertexEdgeDominationNumber :
    (fig2Graph.deleteVertex 0).vertexEdgeDominationNumber = 1 := by
  rw [fig2Graph_deleteVertex_zero_iso_pathGraph.vertexEdgeDominationNumber_eq]
  refine le_antisymm ?_ ?_
  · have hdom2 : (pathGraph 5).IsVertexEdgeDominatingSet
        (({2} : Finset (Fin 5)) : Set (Fin 5)) := by decide
    exact ((pathGraph 5).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom2).trans_eq
      (Finset.card_singleton 2)
  · rw [one_le_vertexEdgeDominationNumber_iff]
    intro hbot
    have hadj : (pathGraph 5).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj

/-- In Figure 2, $0 \in V_{\mathrm{fix}}^0(G)$, showing that a fixed vertex
need not belong to $V^+(G)$. -/
theorem zero_mem_veFixedZero_fig2Graph : (0 : Fin 6) ∈ veFixedZero fig2Graph := by
  refine ⟨fun S hS ↦ ?_, ?_⟩
  · rw [fig2Graph_minVertexEdgeDominatingSets, Finset.mem_singleton] at hS; simp [hS]
  · rw [mem_veRemoveZero, fig2Graph_deleteVertex_zero_vertexEdgeDominationNumber,
      fig2Graph_vertexEdgeDominationNumber]

/-- **Theorem 2.16**: Let $G$ be a graph and $v \in V(G)$. Then $v \in V^0(G)$
if and only if either $v \in V_{\mathrm{bad}}(G)$, or there exists a $\gamma_{ve}(G)$-set $S$
containing $v$ such that $\rho_S(v, R) \ge |R| + 1$ for every $R \subseteq S \setminus \{v\}$,
with equality for at least one such $R$. -/
theorem mem_veRemoveZero_iff_veBad_or_exists_exchange (G : SimpleGraph V) (v : V) :
    v ∈ veRemoveZero G ↔
      v ∈ veBadVertices G ∨
        ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S ∧
          (∀ R ⊆ S.erase v, R.card + 1 ≤ veExchangeNumber G S v R) ∧
          (∃ R ⊆ S.erase v, veExchangeNumber G S v R = R.card + 1) := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · by_cases hbad : v ∈ veBadVertices G
    · exact Or.inl hbad
    · right
      have huniv := (Set.ext_iff.mp (veFixed_union_veFree_union_veBad_eq_univ G) v).mpr
        (Set.mem_univ v)
      obtain ⟨S, hS, hvS⟩ : v ∈ veGoodVertices G := by
        rw [veGoodVertices_eq_veFixed_union_veFree]; exact huniv.resolve_right hbad
      have hnat := deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat hS hvS
      rw [(hzero : (G.deleteVertex v).vertexEdgeDominationNumber =
        G.vertexEdgeDominationNumber)] at hnat
      obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
      have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
      refine ⟨S, hS, hvS, fun R hRsub ↦ ?_, ?_⟩
      · have hle : G.vertexEdgeDominationNumber ≤
            ((S.erase v) \ R).card + veExchangeNumber G S v R := by
          rw [hnat]; exact Finset.inf'_le _ (Finset.mem_powerset.mpr hRsub)
        have hsdiff := Finset.card_sdiff_add_card_eq_card hRsub
        omega
      · obtain ⟨R₀, hR₀, hmin⟩ := Finset.exists_mem_eq_inf'
          (s := (S.erase v).powerset) ⟨∅, Finset.empty_mem_powerset _⟩
          (fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R)
        have hR₀sub := Finset.mem_powerset.mp hR₀
        have hsdiff := Finset.card_sdiff_add_card_eq_card hR₀sub
        refine ⟨R₀, hR₀sub, by omega⟩
  · rintro (hbad | ⟨S, hS, hvS, hge, R₀, hR₀sub, heq⟩)
    · exact veBadVertices_subset_veRemoveZero G hbad
    · have hnat := deleteVertex_vertexEdgeDominationNumber_eq_inf_exchange_nat hS hvS
      obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
      have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
      have hle1 : G.vertexEdgeDominationNumber ≤
          (G.deleteVertex v).vertexEdgeDominationNumber := by
        rw [hnat, Finset.le_inf'_iff ⟨∅, Finset.empty_mem_powerset _⟩]
        intro R hR
        have hRsub := Finset.mem_powerset.mp hR
        have hsdiff := Finset.card_sdiff_add_card_eq_card hRsub
        have hgeR := hge R hRsub
        omega
      have hsdiff := Finset.card_sdiff_add_card_eq_card hR₀sub
      have hinf := Finset.inf'_le
        (f := fun R ↦ ((S.erase v) \ R).card + veExchangeNumber G S v R)
        (Finset.mem_powerset.mpr hR₀sub)
      rw [mem_veRemoveZero]
      omega

/-- **Proposition 2.17(1)**: If $v \in V^0(G)$, then
$\bigcup_{k \ge 2} V_{\mathrm{fix}}^k(G) \subseteq V_{\mathrm{fix}}(G - v)$. -/
theorem mem_veFixedVertices_deleteVertex_of_mem_veFixedShift
    {G : SimpleGraph V} {v : V} (hv : v ∈ veRemoveZero G)
    {u : {w : V // w ≠ v}} {k : ℕ} (hk : 2 ≤ k) (hu : u.1 ∈ veFixedShift G k) :
    u ∈ veFixedVertices (G.deleteVertex v) := by
  intro S hS
  obtain ⟨hSdom, hScard⟩ := ((G.deleteVertex v).mem_minVertexEdgeDominatingSets S).mp hS
  have hzero : (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber := hv
  by_contra huS
  let D : Finset {w : V // w ≠ u.1} :=
    restrictFinsetToDeleteVertex u.1 (insert v (embedFinsetFromDeleteVertex v S))
  have hDdom : (G.deleteVertex u.1).IsVertexEdgeDominatingSet
      (D : Set {w : V // w ≠ u.1}) := by
    intro x y hadj
    by_cases hxv : x.1 = v
    · refine ⟨⟨v, u.2.symm⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
        (Finset.mem_insert_self v _)), Or.inl (((G.deleteVertex u.1).mem_closedNeighborSet
          ⟨v, u.2.symm⟩ x).mpr (Or.inl (Subtype.ext hxv)))⟩
    · by_cases hyv : y.1 = v
      · refine ⟨⟨v, u.2.symm⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
          (Finset.mem_insert_self v _)), Or.inr (((G.deleteVertex u.1).mem_closedNeighborSet
            ⟨v, u.2.symm⟩ y).mpr (Or.inl (Subtype.ext hyv)))⟩
      · obtain ⟨w, hwS, hdomw⟩ := hSdom (x := ⟨x.1, hxv⟩) (y := ⟨y.1, hyv⟩) hadj
        have hwu : w.1 ≠ u.1 := fun h ↦ huS (Subtype.ext h ▸ hwS)
        refine ⟨⟨w.1, hwu⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
          (Finset.mem_insert_of_mem (mem_embedFinsetFromDeleteVertex.mpr ⟨w.2, hwS⟩))), ?_⟩
        rcases hdomw with hx | hy
        · refine Or.inl ?_
          simp only [mem_closedNeighborSet, deleteVertex_adj, Subtype.ext_iff] at hx ⊢
          exact hx
        · refine Or.inr ?_
          simp only [mem_closedNeighborSet, deleteVertex_adj, Subtype.ext_iff] at hy ⊢
          exact hy
  have hle := (G.deleteVertex u.1).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
  have hDcard : D.card ≤ (insert v (embedFinsetFromDeleteVertex v S)).card :=
    card_restrictFinsetToDeleteVertex_le u.1 _
  have hinscard : (insert v (embedFinsetFromDeleteVertex v S)).card ≤ S.card + 1 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hushift := (mem_veFixedShift.mp hu).2
  omega

/-- **Proposition 2.17(2)**: If $v \in V_{\mathrm{free}}^0(G) \cup
V_{\mathrm{bad}}(G)$, then $V_{\mathrm{fix}}(G) \subseteq V_{\mathrm{good}}(G - v)$. -/
theorem mem_veGoodVertices_deleteVertex_of_mem_veFreeZero_union_veBad
    {G : SimpleGraph V} {v : V} (hv : v ∈ veFreeZero G ∪ veBadVertices G)
    {u : {w : V // w ≠ v}} (hu : u.1 ∈ veFixedVertices G) :
    u ∈ veGoodVertices (G.deleteVertex v) := by
  obtain ⟨S, hS, hvS⟩ : ∃ S ∈ G.minVertexEdgeDominatingSets, v ∉ S :=
    hv.elim (fun h ↦ (mem_veFreeZero.mp h).1.2)
      (fun h ↦ let ⟨S, hS⟩ := G.minVertexEdgeDominatingSets_nonempty; ⟨S, hS, h S hS⟩)
  have hzero : (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber :=
    hv.elim (fun h ↦ (mem_veFreeZero.mp h).2) (fun h ↦ veBadVertices_subset_veRemoveZero G h)
  have hDdom := isVertexEdgeDominatingSet_deleteVertex_of_notMem hS hvS
  obtain ⟨_, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hDcard := card_restrictFinsetToDeleteVertex_of_notMem (v := v) hvS
  refine ⟨restrictFinsetToDeleteVertex v S,
    ((G.deleteVertex v).mem_minVertexEdgeDominatingSets _).mpr ⟨hDdom, by omega⟩,
    mem_restrictFinsetToDeleteVertex.mpr (hu S hS)⟩

/-- **Proposition 2.17(3a)**: If $v \in V_{\mathrm{bad}}(G)$, then
$V^-(G) \subseteq V^-(G - v)$. -/
theorem mem_veRemoveMinus_deleteVertex_of_mem_veBad
    {G : SimpleGraph V} {v : V} (hv : v ∈ veBadVertices G)
    {v' : {w : V // w ≠ v}} (hv' : v'.1 ∈ veRemoveMinus G) :
    v' ∈ veRemoveMinus (G.deleteVertex v) := by
  obtain ⟨S, hS⟩ := (G.deleteVertex v'.1).minVertexEdgeDominatingSets_nonempty
  obtain ⟨hSdom, hScard⟩ := ((G.deleteVertex v'.1).mem_minVertexEdgeDominatingSets S).mp hS
  have hvnotS : ⟨v, v'.2.symm⟩ ∉ S :=
    mem_veBadVertices_deleteVertex_of_mem_veRemoveMinus hv' (Or.inl hv) S hS
  let D : Finset {x : {w : V // w ≠ v} // x ≠ v'} :=
    Finset.univ.filter fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩ ∈ S
  have hDdom : ((G.deleteVertex v).deleteVertex v').IsVertexEdgeDominatingSet
      (D : Set {x : {w : V // w ≠ v} // x ≠ v'}) := by
    intro x y hadj
    obtain ⟨w, hwS, hdomw⟩ := hSdom (x := ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩)
      (y := ⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩) hadj
    have hwv : w.1 ≠ v := fun hwv ↦ hvnotS ((Subtype.ext hwv : w = ⟨v, v'.2.symm⟩) ▸ hwS)
    let w' : {x : {w : V // w ≠ v} // x ≠ v'} :=
      ⟨⟨w.1, hwv⟩, fun h ↦ w.2 (congrArg Subtype.val h)⟩
    refine ⟨w', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩), ?_⟩
    rcases hdomw with hx | hy
    · refine Or.inl ?_
      simp only [mem_closedNeighborSet, deleteVertex_adj, Subtype.ext_iff] at hx ⊢
      exact hx
    · refine Or.inr ?_
      simp only [mem_closedNeighborSet, deleteVertex_adj, Subtype.ext_iff] at hy ⊢
      exact hy
  have hle :=
    ((G.deleteVertex v).deleteVertex v').vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
      hDdom
  have hDcard : D.card ≤ S.card := by
    let emb : {x : {w : V // w ≠ v} // x ≠ v'} ↪ {w : V // w ≠ v'.1} :=
      ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
    have hsub : D.map emb ⊆ S := by
      rintro w hw; obtain ⟨x, hxD, rfl⟩ := Finset.mem_map.mp hw; exact (Finset.mem_filter.mp hxD).2
    simpa using Finset.card_le_card hsub
  have hvsub := deleteVertex_vertexEdgeDominationNumber_eq_sub_one hv'
  have hvzero : (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber :=
    veBadVertices_subset_veRemoveZero G hv
  rw [mem_veRemoveMinus]
  omega

/-- **Proposition 2.17(3b)**: If $v \in V_{\mathrm{bad}}(G)$, then for every
$u \in N_G(v)$, $u \notin V^-(G - v)$. -/
theorem notMem_veRemoveMinus_deleteVertex_of_mem_veBad_adj
    {G : SimpleGraph V} {v : V} (hv : v ∈ veBadVertices G)
    {u : {w : V // w ≠ v}} (hu : G.Adj v u.1) :
    u ∉ veRemoveMinus (G.deleteVertex v) := by
  intro humin
  obtain ⟨S', hS'⟩ := ((G.deleteVertex v).deleteVertex u).minVertexEdgeDominatingSets_nonempty
  obtain ⟨hS'dom, hS'card⟩ :=
    (((G.deleteVertex v).deleteVertex u).mem_minVertexEdgeDominatingSets S').mp hS'
  let S : Finset V :=
    insert v (embedFinsetFromDeleteVertex v (embedFinsetFromDeleteVertex u S'))
  have hSdom : G.IsVertexEdgeDominatingSet (S : Set V) := by
    intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      exact ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _),
        G.vertexEdgeDominates_self_left x y⟩
    · by_cases hyv : y = v
      · subst hyv
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y _),
          G.vertexEdgeDominates_self_right x y⟩
      · by_cases hxu : x = u.1
        · subst hxu
          exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
            G.vertexEdgeDominates_of_adj_left hu⟩
        · by_cases hyu : y = u.1
          · subst hyu
            exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v _),
              G.vertexEdgeDominates_of_adj_right hu⟩
          · obtain ⟨w, hwS', hdomw⟩ := hS'dom
              (x := ⟨⟨x, hxv⟩, fun h ↦ hxu (congrArg Subtype.val h)⟩)
              (y := ⟨⟨y, hyv⟩, fun h ↦ hyu (congrArg Subtype.val h)⟩) hadj
            refine ⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (mem_embedFinsetFromDeleteVertex.mpr ⟨w.1.2,
                mem_embedFinsetFromDeleteVertex.mpr ⟨w.2, hwS'⟩⟩)), ?_⟩
            rcases hdomw with hx | hy
            · exact Or.inl (mem_deleteVertex_closedNeighborSet.mp
                (mem_deleteVertex_closedNeighborSet.mp hx))
            · exact Or.inr (mem_deleteVertex_closedNeighborSet.mp
                (mem_deleteVertex_closedNeighborSet.mp hy))
  have hle := G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hSdom
  have hScard : S.card ≤ S'.card + 1 := (Finset.card_insert_le _ _).trans (by simp)
  have husub := deleteVertex_vertexEdgeDominationNumber_eq_sub_one humin
  have hvzero : (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber :=
    veBadVertices_subset_veRemoveZero G hv
  exact hv S ((G.mem_minVertexEdgeDominatingSets S).mpr ⟨hSdom, by omega⟩)
    (Finset.mem_insert_self v _)

end ZeroStructure

/-! ### 3. Private-Edge Neighbors of Fixed Vertices and Counting Bounds (Thm. 2.18–Cor. 2.20) -/

section PrivateEdgeCounting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set $X_v = \{x \in N_G(v) : x \text{ is an endvertex of some }
e \in pe_G[v, S] \cap E(G - v)\}$ of neighbors of `v` incident with a private edge of `v` with
respect to `S` that remains in $G - v$. -/
noncomputable def privateEdgeNeighbors (G : SimpleGraph V) (v : V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦
    G.Adj v x ∧ ∃ y : V, y ≠ v ∧ s(x, y) ∈ vePrivateEdges G v (S : Set V)

@[simp, grind =]
lemma mem_privateEdgeNeighbors {G : SimpleGraph V} {v : V} {S : Finset V} {x : V} :
    x ∈ privateEdgeNeighbors G v S ↔
      G.Adj v x ∧ ∃ y : V, y ≠ v ∧ s(x, y) ∈ vePrivateEdges G v (S : Set V) := by
  classical simp [privateEdgeNeighbors]

/-- **Theorem 2.18(1)**: For every $v \in V_{\mathrm{fix}}(G)$ and every
$\gamma_{ve}(G)$-set $S_v$, $X_v \subseteq V^0(G) \setminus V_{\mathrm{fix}}^0(G)$. -/
theorem privateEdgeNeighbors_subset_veRemoveZero_sdiff_veFixedZero
    {G : SimpleGraph V} {v : V} (hv : v ∈ veFixedVertices G)
    {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets) :
    privateEdgeNeighbors G v S ⊆ veRemoveZeroFinset G \ veFixedZeroFinset G := by
  intro x hx
  obtain ⟨hadjvx, y, _, hpe⟩ := mem_privateEdgeNeighbors.mp hx
  have hxnotmin : x ∉ veRemoveMinus G := by
    intro hxmin
    exact Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint (G.deleteVertex x)).2.1
      (mem_veFixedVertices_deleteVertex_of_mem_veRemoveMinus hxmin hv)
      (mem_veBadVertices_deleteVertex_of_mem_veRemoveMinus (u := ⟨v, G.ne_of_adj hadjvx⟩) hxmin
        (Or.inr ((G.mem_neighborSet x v).mpr hadjvx.symm)))
  have hxnotfix : x ∉ veFixedVertices G := fun hxfix ↦
    (mk_mem_vePrivateEdges_iff.mp hpe).2.2 x
      ⟨Finset.mem_coe.mpr (hxfix S hS), G.ne_of_adj hadjvx.symm⟩
      (G.vertexEdgeDominates_self_left x y)
  have hxnotplus : x ∉ veRemovePlus G := fun hxplus ↦
    hxnotfix (veRemovePlus_subset_veFixedVertices G hxplus)
  have hxzero : x ∈ veRemoveZero G := by
    rcases (Set.ext_iff.mp (veRemove_union_eq_univ G) x).mpr (Set.mem_univ x) with
      (hmin | hzero) | hplus
    · exact False.elim (hxnotmin hmin)
    · exact hzero
    · exact False.elim (hxnotplus hplus)
  rw [Finset.mem_sdiff, mem_veRemoveZeroFinset, mem_veFixedZeroFinset, mem_veFixedZero]
  exact ⟨hxzero, fun h ↦ hxnotfix h.1⟩

/-- **Theorem 2.18(2a)**: For every $v \in V_{\mathrm{fix}}(G)$ and every
$\gamma_{ve}(G)$-set $S_v$, $|X_v| \ge 2$. -/
theorem two_le_card_privateEdgeNeighbors
    {G : SimpleGraph V} {v : V} (hv : v ∈ veFixedVertices G)
    {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets) :
    2 ≤ (privateEdgeNeighbors G v S).card := by
  have hvS : v ∈ S := hv S hS
  obtain ⟨hSdom, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
  have hne : (privateEdgeNeighbors G v S).Nonempty := by
    by_contra! hemp
    have hDdom : (G.deleteVertex v).IsVertexEdgeDominatingSet
        ((restrictFinsetToDeleteVertex v (S.erase v) : Finset {w : V // w ≠ v}) :
          Set {w : V // w ≠ v}) := by
      intro x y hadj
      by_cases hpe : s(x.1, y.1) ∈ vePrivateEdges G v (S : Set V)
      · exfalso
        rcases (mk_mem_vePrivateEdges_iff.mp hpe).2.1 with hxcl | hycl
        · rcases (G.mem_closedNeighborSet v x.1).mp hxcl with hxv | hadjvx
          · exact x.2 hxv
          · have hxmem := mem_privateEdgeNeighbors.mpr ⟨hadjvx, y.1, y.2, hpe⟩
            rw [hemp] at hxmem; exact Finset.notMem_empty x.1 hxmem
        · rcases (G.mem_closedNeighborSet v y.1).mp hycl with hyv | hadjvy
          · exact y.2 hyv
          · have hymem := mem_privateEdgeNeighbors.mpr
              ⟨hadjvy, x.1, x.2, by rwa [Sym2.eq_swap]⟩
            rw [hemp] at hymem; exact Finset.notMem_empty y.1 hymem
      · obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
        by_cases hwv : w = v
        · subst hwv
          rw [mk_mem_vePrivateEdges_iff] at hpe; push Not at hpe
          obtain ⟨u, huS, hdomu⟩ := hpe hadj hdomw
          obtain ⟨huS', huv⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
          refine ⟨⟨u, huv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
            (Finset.mem_erase.mpr ⟨huv, huS'⟩)), ?_⟩
          rcases hdomu with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
        · refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_coe.mp hwS⟩)), ?_⟩
          rcases hdomw with hx | hy
          · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
          · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
    have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
    have hDcard : (restrictFinsetToDeleteVertex v (S.erase v)).card = (S.erase v).card :=
      card_restrictFinsetToDeleteVertex_of_notMem (by simp)
    have hvmin : v ∈ veRemoveMinus G := by rw [mem_veRemoveMinus]; omega
    rw [veRemoveMinus_eq_veFreeMinus] at hvmin
    exact Set.disjoint_left.mp (veFixed_veFree_veBad_pairwiseDisjoint G).1 hv hvmin.1
  by_contra! hlt2
  obtain ⟨x, hxeq⟩ := Finset.card_eq_one.mp
    (le_antisymm (Nat.lt_succ_iff.mp hlt2) (Finset.card_pos.mpr hne))
  obtain ⟨hadjvx, y, _, hpexy⟩ :=
    mem_privateEdgeNeighbors.mp (hxeq ▸ Finset.mem_singleton_self x)
  have hxnotS : x ∉ S := fun hxS ↦
    (mk_mem_vePrivateEdges_iff.mp hpexy).2.2 x
      ⟨Finset.mem_coe.mpr hxS, G.ne_of_adj hadjvx.symm⟩
      (G.vertexEdgeDominates_self_left x y)
  let S' : Finset V := insert x (S.erase v)
  have hS'dom : G.IsVertexEdgeDominatingSet (S' : Set V) := by
    intro a b hadj
    by_cases hpe : s(a, b) ∈ vePrivateEdges G v (S : Set V)
    · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), ?_⟩
      by_cases hav : a = v
      · subst hav; exact G.vertexEdgeDominates_of_adj_left hadjvx.symm
      · by_cases hbv : b = v
        · subst hbv; exact G.vertexEdgeDominates_of_adj_right hadjvx.symm
        · rcases (mk_mem_vePrivateEdges_iff.mp hpe).2.1 with hacl | hbcl
          · rcases (G.mem_closedNeighborSet v a).mp hacl with rfl | hadjva
            · exact False.elim (hav rfl)
            · have hamem := mem_privateEdgeNeighbors.mpr ⟨hadjva, b, hbv, hpe⟩
              rw [hxeq, Finset.mem_singleton] at hamem; subst hamem
              exact G.vertexEdgeDominates_self_left a b
          · rcases (G.mem_closedNeighborSet v b).mp hbcl with rfl | hadjvb
            · exact False.elim (hbv rfl)
            · have hbmem := mem_privateEdgeNeighbors.mpr
                ⟨hadjvb, a, hav, by rwa [Sym2.eq_swap]⟩
              rw [hxeq, Finset.mem_singleton] at hbmem; subst hbmem
              exact G.vertexEdgeDominates_self_right a b
    · obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
      by_cases hwv : w = v
      · subst hwv
        rw [mk_mem_vePrivateEdges_iff] at hpe; push Not at hpe
        obtain ⟨u, huS, hdomu⟩ := hpe hadj hdomw
        obtain ⟨huS', huv⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨huv, huS'⟩)), hdomu⟩
      · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hwv, Finset.mem_coe.mp hwS⟩)), hdomw⟩
  have hS'card : S'.card = G.vertexEdgeDominationNumber := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hxnotS (Finset.mem_of_mem_erase h))]; omega
  have hvS' := hv S' ((G.mem_minVertexEdgeDominatingSets S').mpr ⟨hS'dom, hS'card⟩)
  simp only [S', Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
    or_false] at hvS'
  exact G.ne_of_adj hadjvx hvS'

/-- **Theorem 2.18(2b)**: For every $v \in V_{\mathrm{fix}}(G)$ and every
$\gamma_{ve}(G)$-set $S_v$, $|X_v| \ge \gamma_{ve}(G - v) - \gamma_{ve}(G) + 1$, written without
truncation as $\gamma_{ve}(G - v) + 1 \le \gamma_{ve}(G) + |X_v|$. -/
theorem deleteVertex_vertexEdgeDominationNumber_add_one_le_add_card_privateEdgeNeighbors
    {G : SimpleGraph V} {v : V} (hv : v ∈ veFixedVertices G)
    {S : Finset V} (hS : S ∈ G.minVertexEdgeDominatingSets) :
    (G.deleteVertex v).vertexEdgeDominationNumber + 1 ≤
      G.vertexEdgeDominationNumber + (privateEdgeNeighbors G v S).card := by
  have hvS : v ∈ S := hv S hS
  obtain ⟨hSdom, hScard⟩ := (G.mem_minVertexEdgeDominatingSets S).mp hS
  have hSerase : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hvS
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hvS⟩
  let D : Finset {w : V // w ≠ v} :=
    restrictFinsetToDeleteVertex v ((S.erase v) ∪ privateEdgeNeighbors G v S)
  have hDdom : (G.deleteVertex v).IsVertexEdgeDominatingSet (D : Set {w : V // w ≠ v}) := by
    intro x y hadj
    by_cases hpe : s(x.1, y.1) ∈ vePrivateEdges G v (S : Set V)
    · rcases (mk_mem_vePrivateEdges_iff.mp hpe).2.1 with hxcl | hycl
      · rcases (G.mem_closedNeighborSet v x.1).mp hxcl with hxv | hadjvx
        · exact False.elim (x.2 hxv)
        · refine ⟨x, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
            (Finset.mem_union_right _ (mem_privateEdgeNeighbors.mpr
              ⟨hadjvx, y.1, y.2, hpe⟩))), (G.deleteVertex v).vertexEdgeDominates_self_left x y⟩
      · rcases (G.mem_closedNeighborSet v y.1).mp hycl with hyv | hadjvy
        · exact False.elim (y.2 hyv)
        · refine ⟨y, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
            (Finset.mem_union_right _ (mem_privateEdgeNeighbors.mpr
              ⟨hadjvy, x.1, x.2, by rwa [Sym2.eq_swap]⟩))),
            (G.deleteVertex v).vertexEdgeDominates_self_right x y⟩
    · obtain ⟨w, hwS, hdomw⟩ := hSdom hadj
      by_cases hwv : w = v
      · subst hwv
        rw [mk_mem_vePrivateEdges_iff] at hpe; push Not at hpe
        obtain ⟨u, huS, hdomu⟩ := hpe hadj hdomw
        obtain ⟨huS', huv⟩ : u ∈ S ∧ u ≠ w := by simpa [Set.mem_sdiff] using huS
        refine ⟨⟨u, huv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv, huS'⟩))), ?_⟩
        rcases hdomu with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
      · refine ⟨⟨w, hwv⟩, Finset.mem_coe.mpr (mem_restrictFinsetToDeleteVertex.mpr
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwv, Finset.mem_coe.mp hwS⟩))), ?_⟩
        rcases hdomw with hx | hy
        · exact Or.inl (mem_deleteVertex_closedNeighborSet.mpr hx)
        · exact Or.inr (mem_deleteVertex_closedNeighborSet.mpr hy)
  have hle := (G.deleteVertex v).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hDdom
  have hDcard : D.card ≤ (S.erase v).card + (privateEdgeNeighbors G v S).card :=
    (card_restrictFinsetToDeleteVertex_le v _).trans (Finset.card_union_le _ _)
  omega

/-- **Theorem 2.18(3)**: For distinct $u, v \in V_{\mathrm{fix}}(G)$ and any
$\gamma_{ve}(G)$-sets $S_u, S_v$, the sets $X_u$ and $X_v$ are disjoint. -/
theorem disjoint_privateEdgeNeighbors
    {G : SimpleGraph V} {u v : V} (hu : u ∈ veFixedVertices G) (huv : u ≠ v)
    {Su Sv : Finset V} (hSv : Sv ∈ G.minVertexEdgeDominatingSets) :
    Disjoint (privateEdgeNeighbors G u Su) (privateEdgeNeighbors G v Sv) := by
  rw [Finset.disjoint_left]
  intro x hxu hxv
  obtain ⟨hadjux, _, _, _⟩ := mem_privateEdgeNeighbors.mp hxu
  obtain ⟨_, y, _, hpexy⟩ := mem_privateEdgeNeighbors.mp hxv
  exact (mk_mem_vePrivateEdges_iff.mp hpexy).2.2 u ⟨Finset.mem_coe.mpr (hu Sv hSv), huv⟩
    (G.vertexEdgeDominates_of_adj_left hadjux)

/-- **Corollary 2.19(1)**: For every graph $G$,
$|V^0(G)| \ge 3|V_{\mathrm{fix}}^0(G)| + \sum_{v \in V^+(G)} (\gamma_{ve}(G - v) -
\gamma_{ve}(G) + 1)$. -/
theorem card_veRemoveZero_ge_three_mul_veFixedZero_add_sum (G : SimpleGraph V) :
    3 * (veFixedZeroFinset G).card +
      ∑ v ∈ veRemovePlusFinset G,
        ((G.deleteVertex v).vertexEdgeDominationNumber - G.vertexEdgeDominationNumber + 1) ≤
      (veRemoveZeroFinset G).card := by
  let S₀ : Finset V := Classical.choose G.minVertexEdgeDominatingSets_nonempty
  have hS₀ : S₀ ∈ G.minVertexEdgeDominatingSets :=
    Classical.choose_spec G.minVertexEdgeDominatingSets_nonempty
  have hsub : (veFixedVerticesFinset G).biUnion (fun v ↦ privateEdgeNeighbors G v S₀) ⊆
      veRemoveZeroFinset G \ veFixedZeroFinset G := by
    intro x hx; obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
    exact privateEdgeNeighbors_subset_veRemoveZero_sdiff_veFixedZero
      (mem_veFixedVerticesFinset.mp hv) hS₀ hxv
  have hdisj : ((veFixedVerticesFinset G : Set V)).PairwiseDisjoint
      (fun v ↦ privateEdgeNeighbors G v S₀) := fun u hu _ _ huv ↦
    disjoint_privateEdgeNeighbors (mem_veFixedVerticesFinset.mp hu) huv hS₀
  have hcardsdiff := Finset.card_sdiff_of_subset (veFixedZeroFinset_subset_veRemoveZeroFinset G)
  have hsum_le : ∑ v ∈ veFixedVerticesFinset G, (privateEdgeNeighbors G v S₀).card ≤
      (veRemoveZeroFinset G).card - (veFixedZeroFinset G).card := by
    rw [← Finset.card_biUnion hdisj, ← hcardsdiff]; exact Finset.card_le_card hsub
  rw [veFixedVerticesFinset_eq_union,
    Finset.sum_union (disjoint_veFixedZeroFinset_veRemovePlusFinset G)] at hsum_le
  have hsum0 : 2 * (veFixedZeroFinset G).card ≤
      ∑ v ∈ veFixedZeroFinset G, (privateEdgeNeighbors G v S₀).card := by
    calc 2 * (veFixedZeroFinset G).card = ∑ _v ∈ veFixedZeroFinset G, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ veFixedZeroFinset G, (privateEdgeNeighbors G v S₀).card :=
        Finset.sum_le_sum fun v hv ↦ two_le_card_privateEdgeNeighbors
          (mem_veFixedZero.mp (mem_veFixedZeroFinset.mp hv)).1 hS₀
  have hsumplus : ∑ v ∈ veRemovePlusFinset G,
      ((G.deleteVertex v).vertexEdgeDominationNumber - G.vertexEdgeDominationNumber + 1) ≤
      ∑ v ∈ veRemovePlusFinset G, (privateEdgeNeighbors G v S₀).card := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvplus := mem_veRemovePlusFinset.mp hv
    have hbound := deleteVertex_vertexEdgeDominationNumber_add_one_le_add_card_privateEdgeNeighbors
      (veRemovePlus_subset_veFixedVertices G hvplus) hS₀
    have hgt : G.vertexEdgeDominationNumber < (G.deleteVertex v).vertexEdgeDominationNumber :=
      hvplus
    omega
  have h0le := Finset.card_le_card (veFixedZeroFinset_subset_veRemoveZeroFinset G)
  omega

/-- **Corollary 2.19(2)**: For every graph $G$,
$|V^0(G)| \ge 3|V_{\mathrm{fix}}^0(G)| + 2|V^+(G)|$. -/
theorem card_veRemoveZero_ge_three_mul_veFixedZero_add_two_mul_veRemovePlus (G : SimpleGraph V) :
    3 * (veFixedZeroFinset G).card + 2 * (veRemovePlusFinset G).card ≤
      (veRemoveZeroFinset G).card := by
  have h1 := card_veRemoveZero_ge_three_mul_veFixedZero_add_sum G
  have h2 : 2 * (veRemovePlusFinset G).card ≤ ∑ v ∈ veRemovePlusFinset G,
      ((G.deleteVertex v).vertexEdgeDominationNumber - G.vertexEdgeDominationNumber + 1) := by
    calc 2 * (veRemovePlusFinset G).card = ∑ _v ∈ veRemovePlusFinset G, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ veRemovePlusFinset G,
            ((G.deleteVertex v).vertexEdgeDominationNumber - G.vertexEdgeDominationNumber + 1) :=
        Finset.sum_le_sum fun v hv ↦ by
          have hgt : G.vertexEdgeDominationNumber <
              (G.deleteVertex v).vertexEdgeDominationNumber := mem_veRemovePlusFinset.mp hv
          omega
  omega

/-- **Corollary 2.19(3)**: For every graph $G$,
$3|V_{\mathrm{fix}}(G)| \le |V(G)| - |V^-(G)|$. -/
theorem three_mul_card_veFixedVertices_le (G : SimpleGraph V) :
    3 * (veFixedVerticesFinset G).card ≤ Fintype.card V - (veRemoveMinusFinset G).card := by
  have h1 := card_veRemoveZero_ge_three_mul_veFixedZero_add_two_mul_veRemovePlus G
  have h2 := card_veFixedVerticesFinset_eq G
  have h3 := card_veRemove_partition G
  omega

/-- **Corollary 2.20**: Let $G$ be a graph. Then
$\gamma_{ve}(G) \ne \gamma_{ve}(G - v)$ for every $v \in V(G)$ (i.e. $G \in \mathcal{CVR}_{ve}$)
if and only if $V(G) = V^-(G)$. -/
theorem isVeVertexCritical_iff_veRemoveMinus_eq_univ (G : SimpleGraph V) :
    IsVeVertexCritical G ↔ veRemoveMinus G = Set.univ := by
  rw [isVeVertexCritical_iff_veRemoveZero_eq_empty]
  refine ⟨fun h0 ↦ ?_, fun hmin ↦ ?_⟩
  · have h0fin : veRemoveZeroFinset G = ∅ := by ext v; simp [h0]
    have hbound := card_veRemoveZero_ge_three_mul_veFixedZero_add_two_mul_veRemovePlus G
    rw [h0fin, Finset.card_empty] at hbound
    have hplusfin : veRemovePlusFinset G = ∅ := by rw [← Finset.card_eq_zero]; omega
    ext v
    simp only [Set.mem_univ, iff_true]
    rcases (Set.ext_iff.mp (veRemove_union_eq_univ G) v).mpr (Set.mem_univ v) with
      (hm | hz) | hp
    · exact hm
    · rw [h0] at hz; exact False.elim (Set.notMem_empty v hz)
    · have hp' : v ∈ veRemovePlusFinset G := mem_veRemovePlusFinset.mpr hp
      rw [hplusfin] at hp'; exact False.elim (Finset.notMem_empty v hp')
  · ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hz ↦ Set.disjoint_left.mp (veRemove_pairwiseDisjoint G).1 (hmin ▸ Set.mem_univ v) hz

/-- Private-edge characterization of $\mathcal{CVR}_{ve}$ (Corollary 2.5 + Corollary 2.20,
`line 929`): $G \in \mathcal{CVR}_{ve}$ if and only if for every $v \in V(G)$, there exists a
$\gamma_{ve}(G)$-set $S$ with $v \in S$ and
$\emptyset \ne pe_G[v, S] \subseteq \{uv : u \in N_G(v)\}$. -/
theorem isVeVertexCritical_iff_forall_exists_vePrivateEdges (G : SimpleGraph V) :
    IsVeVertexCritical G ↔
      ∀ v : V, ∃ S ∈ G.minVertexEdgeDominatingSets, v ∈ S ∧
        (vePrivateEdges G v (S : Set V)).Nonempty ∧
        vePrivateEdges G v (S : Set V) ⊆ incidentEdges G v := by
  rw [isVeVertexCritical_iff_veRemoveMinus_eq_univ, veRemoveMinus_eq_univ_iff]

/-- **Non-converse of Corollary 2.20 (`lines 931–934`)**: While $V^0(G) = \emptyset$ implies
$V^+(G) = \emptyset$, the converse fails: for any $n \ge 2$, the star graph $G = K_{1,n}$
satisfies $V^+(G) = \emptyset$ and $V^0(G) \ne \emptyset$. -/
theorem starGraph_veRemovePlus_eq_empty_and_veRemoveZero_nonempty {n : ℕ} (hn : 2 ≤ n) :
    let G := starGraph (0 : Fin (n + 1))
    veRemovePlus G = ∅ ∧ (veRemoveZero G).Nonempty := by
  intro G
  have hnt : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hGnum : G.vertexEdgeDominationNumber = 1 :=
    vertexEdgeDominationNumber_starGraph (0 : Fin (n + 1))
  have hleaf_zero : ∀ v : Fin (n + 1), v ≠ 0 → v ∈ veRemoveZero G := by
    intro v hv
    let w : {u : Fin (n + 1) // u ≠ v} := ⟨0, hv.symm⟩
    have hcard_del : 2 ≤ Fintype.card {u : Fin (n + 1) // u ≠ v} := by
      simp [Fintype.card_subtype_compl, hn]
    have hnt_del : Nontrivial {u : Fin (n + 1) // u ≠ v} :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdel_eq : G.deleteVertex v = starGraph w := by
      ext x y
      simp only [G, deleteVertex_adj, starGraph_adj, ne_eq, Subtype.ext_iff, w]
    rw [mem_veRemoveZero, hdel_eq, vertexEdgeDominationNumber_starGraph, hGnum]
  refine ⟨?_, ⟨⟨1, by omega⟩, hleaf_zero ⟨1, by omega⟩ (by simp [Fin.ext_iff])⟩⟩
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  by_cases hv : v = 0
  · subst hv
    have h0 : (G.deleteVertex 0).vertexEdgeDominationNumber = 0 :=
      (sharpness_lower_starGraph (k := n) (by omega)).2
    rw [mem_veRemovePlus, hGnum]
    omega
  · intro hplus
    exact Set.disjoint_left.mp (veRemove_pairwiseDisjoint G).2.2 (hleaf_zero v hv) hplus

end PrivateEdgeCounting

end Papers.arxiv_2610_26912
