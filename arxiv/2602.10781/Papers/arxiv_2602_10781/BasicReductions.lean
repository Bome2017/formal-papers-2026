module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernestine Großmann, Christian Schulz,
   Darren Strash, Antonie Wagner, "Data Reductions for the Strong Maximum Independent Set
   Problem in Hypergraphs", arXiv:2602.10781, https://arxiv.org/abs/2602.10781. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10781.Defs
public import Papers.arxiv_2602_10781.Formulations

/-!
# Data Reductions 1–5: Edge, Low-Degree, and Twin Reductions

This module formalizes the first five exact data reduction rules from Section 4.2
(`sec:data_reductions`, `main.tex:608-680`) of *Data Reductions for the Strong Maximum Independent
Set Problem in Hypergraphs* (`arXiv:2602.10781`):

- **Reduction 1 (Size-One Edges, `main.tex:608-613`)**:
  `reduction_sizeOneEdge` — removing a hyperedge `e` of cardinality `1` preserves adjacency,
  strong independent sets, maximum strong independent sets, and `α(H)`.
- **Reduction 2 (Edge Domination, `main.tex:615-623`)**:
  `reduction_edgeDomination` — removing a hyperedge `e₁` dominated by a distinct hyperedge
  `e₂ ≠ e₁` (`e₁ ⊆ e₂`, covering both strict containment and parallel hyperedges) preserves
  adjacency, strong independent sets, maximum strong independent sets, and `α(H)`.
- **Reduction 3 (Degree-Zero, `main.tex:626-633`)**:
  `reduction_degreeZero` — any degree-`0` vertex belongs to every MIS, satisfies
  `α(H) = α(H - v) + 1`, and lifts every MIS `I'` of `H - v` to `insert v I'`.
- **Reduction 4 (Degree-One, `main.tex:635-651`)**:
  `reduction_degreeOne` — any degree-`1` vertex belongs to some MIS, satisfies
  `α(H) = α(H - N[v]) + 1`, and lifts every MIS `I'` of `H - N[v]` to `insert v I'`.
- **Reduction 5 (Twins, `main.tex:653-680`)**:
  `IsTwinSet`, `minDegreeOn`, `IsTwinSet.strongIndepNum_trace_neighborSetOfSet_le`, and
  `reduction_twins` — using Minimum Edge Cover weak duality to prove `α(H_{N(T)}) ≤ δ_T`,
  establishing `α(H) = α(H - N[T]) + |T|` and lifting `I' ∪ T` whenever `δ_T ≤ |T|`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_10781

section EdgeReductions

variable {V E : Type*}

/-- **Reduction 1 (Size-One Edges, adjacency preservation)**: removing a hyperedge `e` of size `1`
does not change vertex adjacency (`main.tex:612`). -/
theorem sizeOneEdge_adj_iff {H : MultiHypergraph V E} {e : E} (hcard : #(H.inc e) = 1)
    {u v : V} : Adj (deleteEdge H e) u v ↔ Adj H u v := by
  rw [adj_iff, adj_iff]
  refine and_congr_right fun hne ↦ ?_
  constructor
  · rintro ⟨e', he', hu, hv⟩
    rw [deleteEdge_inc_of_mem he'] at hu hv
    exact ⟨e', (mem_deleteEdge_edges_iff.mp he').1, hu, hv⟩
  · rintro ⟨e', he', hu, hv⟩
    have hee' : e' ≠ e := by
      rintro rfl
      exact hne (Finset.card_le_one.mp (le_of_eq hcard) u hu v hv)
    have hmem : e' ∈ (deleteEdge H e).edges := mem_deleteEdge_edges_iff.mpr ⟨he', hee'⟩
    exact ⟨e', hmem, deleteEdge_inc_of_mem hmem ▸ hu, deleteEdge_inc_of_mem hmem ▸ hv⟩

/-- Removing a size-`1` hyperedge preserves the family of strong independent sets. -/
theorem sizeOneEdge_isStrongIndepSet_iff {H : MultiHypergraph V E} {e : E}
    (hcard : #(H.inc e) = 1) {I : Finset V} :
    IsStrongIndepSet (deleteEdge H e) I ↔ IsStrongIndepSet H I := by
  rw [isStrongIndepSet_iff_pairwise_not_adj, isStrongIndepSet_iff_pairwise_not_adj,
    deleteEdge_verts]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h u hu v hv hne hadj ↦ h hu hv hne ((sizeOneEdge_adj_iff hcard).mpr hadj),
    fun h u hu v hv hne hadj ↦ h hu hv hne ((sizeOneEdge_adj_iff hcard).mp hadj)⟩

/-- Removing a size-`1` hyperedge preserves `strongIndepNum`. -/
theorem sizeOneEdge_strongIndepNum_eq {H : MultiHypergraph V E} {e : E}
    (hcard : #(H.inc e) = 1) :
    strongIndepNum (deleteEdge H e) = strongIndepNum H := by
  refine le_antisymm ?_ ?_
  · rw [strongIndepNum_le_iff]
    intro I hI
    exact ((sizeOneEdge_isStrongIndepSet_iff hcard).mp hI).card_le_strongIndepNum
  · rw [strongIndepNum_le_iff]
    intro I hI
    exact ((sizeOneEdge_isStrongIndepSet_iff hcard).mpr hI).card_le_strongIndepNum

/-- **Reduction 1 (Size-One Edges, `main.tex:608-613`)**: removing a
hyperedge `e ∈ H.edges` with `|e| = 1` strictly reduces `#H.edges` while preserving `α(H)` and
every maximum strong independent set (`I = I'`). -/
theorem reduction_sizeOneEdge {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges)
    (hcard : #(H.inc e) = 1) :
    #(deleteEdge H e).edges < #H.edges ∧
      strongIndepNum (deleteEdge H e) = strongIndepNum H ∧
      ∀ I' : Finset V,
        IsMaximumStrongIndepSet (deleteEdge H e) I' ↔ IsMaximumStrongIndepSet H I' := by
  refine ⟨card_deleteEdge_edges_lt he, sizeOneEdge_strongIndepNum_eq hcard, fun I' ↦ ?_⟩
  rw [isMaximumStrongIndepSet_iff_card_eq, isMaximumStrongIndepSet_iff_card_eq,
    sizeOneEdge_isStrongIndepSet_iff hcard, sizeOneEdge_strongIndepNum_eq hcard]

/-- **Reduction 2 (Edge Domination, adjacency preservation)**: if `e₁ ≠ e₂ ∈ H.edges` satisfy
`H.inc e₁ ⊆ H.inc e₂`, removing `e₁` preserves vertex adjacency (`main.tex:620-621`). -/
theorem edgeDomination_adj_iff {H : MultiHypergraph V E} {e₁ e₂ : E}
    (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) (hsub : H.inc e₁ ⊆ H.inc e₂) {u v : V} :
    Adj (deleteEdge H e₁) u v ↔ Adj H u v := by
  rw [adj_iff, adj_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, he, hu, hv⟩
    rw [deleteEdge_inc_of_mem he] at hu hv
    exact ⟨e, (mem_deleteEdge_edges_iff.mp he).1, hu, hv⟩
  · rintro ⟨e, he, hu, hv⟩
    by_cases hee₁ : e = e₁
    · subst hee₁
      have hmem₂ : e₂ ∈ (deleteEdge H e).edges := mem_deleteEdge_edges_iff.mpr ⟨he₂, hne.symm⟩
      exact ⟨e₂, hmem₂, deleteEdge_inc_of_mem hmem₂ ▸ hsub hu,
        deleteEdge_inc_of_mem hmem₂ ▸ hsub hv⟩
    · have hmem : e ∈ (deleteEdge H e₁).edges := mem_deleteEdge_edges_iff.mpr ⟨he, hee₁⟩
      exact ⟨e, hmem, deleteEdge_inc_of_mem hmem ▸ hu, deleteEdge_inc_of_mem hmem ▸ hv⟩

/-- Removing a dominated hyperedge preserves the family of strong independent sets. -/
theorem edgeDomination_isStrongIndepSet_iff {H : MultiHypergraph V E} {e₁ e₂ : E}
    (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) (hsub : H.inc e₁ ⊆ H.inc e₂) {I : Finset V} :
    IsStrongIndepSet (deleteEdge H e₁) I ↔ IsStrongIndepSet H I := by
  rw [isStrongIndepSet_iff_pairwise_not_adj, isStrongIndepSet_iff_pairwise_not_adj,
    deleteEdge_verts]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h u hu v hv hne' hadj ↦ h hu hv hne' ((edgeDomination_adj_iff he₂ hne hsub).mpr hadj),
    fun h u hu v hv hne' hadj ↦ h hu hv hne' ((edgeDomination_adj_iff he₂ hne hsub).mp hadj)⟩

/-- Removing a dominated hyperedge preserves `strongIndepNum`. -/
theorem edgeDomination_strongIndepNum_eq {H : MultiHypergraph V E} {e₁ e₂ : E}
    (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) (hsub : H.inc e₁ ⊆ H.inc e₂) :
    strongIndepNum H = strongIndepNum (deleteEdge H e₁) := by
  refine le_antisymm ?_ ?_
  · rw [strongIndepNum_le_iff]
    intro I hI
    exact ((edgeDomination_isStrongIndepSet_iff he₂ hne hsub).mpr hI).card_le_strongIndepNum
  · rw [strongIndepNum_le_iff]
    intro I hI
    exact ((edgeDomination_isStrongIndepSet_iff he₂ hne hsub).mp hI).card_le_strongIndepNum

/-- **Reduction 2 (Edge Domination, `main.tex:615-623`)**: if
`e₁ ≠ e₂ ∈ H.edges` with `H.inc e₁ ⊆ H.inc e₂`, removing `e₁` yields `H' = (V, E \ {e₁})` with
strictly fewer edges, `α(H) = α(H')`, and identical maximum strong independent sets (`I = I'`).
Note that `e₁ ≠ e₂` is explicit in the source proof (`main.tex:620`). -/
theorem reduction_edgeDomination {H : MultiHypergraph V E} {e₁ e₂ : E}
    (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) (hsub : H.inc e₁ ⊆ H.inc e₂) :
    #(deleteEdge H e₁).edges < #H.edges ∧
      strongIndepNum H = strongIndepNum (deleteEdge H e₁) ∧
      ∀ I' : Finset V,
        IsMaximumStrongIndepSet (deleteEdge H e₁) I' ↔ IsMaximumStrongIndepSet H I' := by
  refine ⟨card_deleteEdge_edges_lt he₁, edgeDomination_strongIndepNum_eq he₂ hne hsub, fun I' ↦ ?_⟩
  rw [isMaximumStrongIndepSet_iff_card_eq, isMaximumStrongIndepSet_iff_card_eq,
    edgeDomination_isStrongIndepSet_iff he₂ hne hsub, edgeDomination_strongIndepNum_eq he₂ hne hsub]

end EdgeReductions

section LowDegreeReductions

variable {V E : Type*}

/-- Every degree-`0` vertex `v ∈ H.verts` belongs to every maximum strong independent set of `H`
(`main.tex:632`). -/
theorem degreeZero_mem_every_mis {H : MultiHypergraph V E} {v : V}
    (hv : v ∈ H.verts) (hd : H.degree v = 0) {I : Finset V}
    (hI : IsMaximumStrongIndepSet H I) : v ∈ I := by
  classical
  by_contra hvI
  have hno : ∀ u ∈ I, ¬ Adj H v u := by
    intro u _ hadj
    have hu : u ∈ neighborSet H v := mem_neighborSet_iff.mpr hadj
    rw [neighborSet_eq_empty_of_degree_eq_zero hd] at hu
    exact Finset.notMem_empty u hu
  have hins : IsStrongIndepSet H (insert v I) := hI.isStrongIndepSet.insert hv hno
  have hle : #(insert v I) ≤ #I := hI.le_card hins
  rw [Finset.card_insert_of_notMem hvI] at hle
  omega

/-- **Reduction 3 (Degree-Zero, `main.tex:626-633`)**: for `v ∈ H.verts`
with `d(v) = 0`, removing `v` yields `H' = H - v` with `α(H) = α(H') + 1` and lifting
`I = insert v I'` for every MIS `I'` of `H'`. -/
theorem reduction_degreeZero [DecidableEq V] {H : MultiHypergraph V E} {v : V}
    (hv : v ∈ H.verts) (hd : H.degree v = 0) :
    strongIndepNum H = strongIndepNum (deleteVert H v) + 1 ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVert H v) I' →
        IsMaximumStrongIndepSet H (insert v I') := by
  have hN : closedNeighborSetOfSet H {v} = {v} := by
    rw [closedNeighborSetOfSet_singleton, closedNeighborSet_eq_insert,
      neighborSet_eq_empty_of_degree_eq_zero hd]
    rfl
  have hbound : ∀ I : Finset V, IsStrongIndepSet H I →
      #(I ∩ closedNeighborSetOfSet H {v}) ≤ #({v} : Finset V) := by
    intro I _
    rw [hN]
    exact Finset.card_le_card Finset.inter_subset_right
  have hsafe := safe_inclusion (singleton_isStrongIndepSet hv) hbound
  rw [hN, Finset.card_singleton, ← deleteVert_eq_deleteVerts_singleton] at hsafe
  refine ⟨hsafe.1, fun I' hI' ↦ ?_⟩
  have h := hsafe.2 I' hI'
  simpa only [Finset.union_singleton] using h

/-- For a degree-`1` vertex `v` with unique incident hyperedge `e`, its closed neighborhood equals
`H.inc e`. -/
theorem closedNeighborSet_eq_inc_of_incEdges_eq_singleton {H : MultiHypergraph V E}
    {v : V} {e : E} (hinc : H.incEdges v = {e}) :
    closedNeighborSet H v = H.inc e := by
  have he : e ∈ H.edges ∧ v ∈ H.inc e :=
    MultiHypergraph.mem_incEdges_iff.mp (hinc ▸ Finset.mem_singleton_self e)
  ext u
  rw [mem_closedNeighborSet_iff, adj_iff]
  constructor
  · rintro (rfl | ⟨-, e', he', hv', hu'⟩)
    · exact he.2
    · have he'mem : e' ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨he', hv'⟩
      rw [hinc, Finset.mem_singleton] at he'mem
      exact he'mem ▸ hu'
  · intro hu
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨Ne.symm huv, e, he.1, he.2, hu⟩

/-- Any vertex of degree `1` belongs to some maximum strong independent set of `H`
(`main.tex:641-650`). -/
theorem degreeOne_exists_mis_mem {H : MultiHypergraph V E} {v : V}
    (hv : v ∈ H.verts) (hd : H.degree v = 1) :
    ∃ I : Finset V, IsMaximumStrongIndepSet H I ∧ v ∈ I := by
  classical
  obtain ⟨e, hinc⟩ := Finset.card_eq_one.mp (MultiHypergraph.degree_def H v ▸ hd)
  have hN : closedNeighborSet H v = H.inc e :=
    closedNeighborSet_eq_inc_of_incEdges_eq_singleton hinc
  have he : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp
    (hinc ▸ Finset.mem_singleton_self e)).1
  obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
  by_cases hvI : v ∈ I
  · exact ⟨I, hImis, hvI⟩
  · by_cases hhit : (I ∩ neighborSet H v).Nonempty
    · obtain ⟨u, hu⟩ := hhit
      rcases Finset.mem_inter.mp hu with ⟨huI, huN⟩
      have hu_ne : u ≠ v := (mem_neighborSet_iff.mp huN).ne.symm
      have hno : ∀ w ∈ I.erase u, ¬ Adj H v w := by
        intro w hw hadj
        rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
        have hw_inc : w ∈ H.inc e := hN ▸ mem_closedNeighborSet_iff.mpr (Or.inr hadj)
        have hu_inc : u ∈ H.inc e :=
          hN ▸ neighborSet_subset_closedNeighborSet H v huN
        exact hwu (hImis.isStrongIndepSet.eq_of_mem_inc he hwI huI hw_inc hu_inc)
      have hIstar : IsStrongIndepSet H (insert v (I.erase u)) :=
        (hImis.isStrongIndepSet.subset (Finset.erase_subset u I)).insert hv hno
      have hv_not : v ∉ I.erase u := fun h ↦ hvI (Finset.mem_of_mem_erase h)
      have hcard_star : #(insert v (I.erase u)) = strongIndepNum H := by
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem huI]
        have hpos : 0 < #I := Finset.card_pos.mpr ⟨u, huI⟩
        omega
      exact ⟨insert v (I.erase u),
        isMaximumStrongIndepSet_iff_card_eq.mpr ⟨hIstar, hcard_star⟩,
        Finset.mem_insert_self v _⟩
    · have hno : ∀ w ∈ I, ¬ Adj H v w := fun w hw hadj ↦
        hhit ⟨w, Finset.mem_inter.mpr ⟨hw, mem_neighborSet_iff.mpr hadj⟩⟩
      have hins : IsStrongIndepSet H (insert v I) := hImis.isStrongIndepSet.insert hv hno
      have hle : #(insert v I) ≤ #I := hImis.le_card hins
      rw [Finset.card_insert_of_notMem hvI] at hle
      omega

/-- **Reduction 4 (Degree-One, `main.tex:635-651`)**: for `v ∈ H.verts` with
`d(v) = 1`, setting `H' = H - N[v]` yields `α(H) = α(H') + 1` and lifts every MIS `I'` of `H'` to
`I = insert v I'`. -/
theorem reduction_degreeOne [DecidableEq V] {H : MultiHypergraph V E} {v : V}
    (hv : v ∈ H.verts) (hd : H.degree v = 1) :
    strongIndepNum H = strongIndepNum (deleteVerts H (closedNeighborSet H v)) + 1 ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H (closedNeighborSet H v)) I' →
        IsMaximumStrongIndepSet H (insert v I') := by
  obtain ⟨e, hinc⟩ := Finset.card_eq_one.mp (MultiHypergraph.degree_def H v ▸ hd)
  have he : e ∈ H.edges := (MultiHypergraph.mem_incEdges_iff.mp
    (hinc ▸ Finset.mem_singleton_self e)).1
  have hN : closedNeighborSet H v = H.inc e :=
    closedNeighborSet_eq_inc_of_incEdges_eq_singleton hinc
  have hbound : ∀ I : Finset V, IsStrongIndepSet H I →
      #(I ∩ closedNeighborSetOfSet H {v}) ≤ #({v} : Finset V) := by
    intro I hI
    rw [closedNeighborSetOfSet_singleton, hN, Finset.card_singleton]
    exact hI.card_inter_inc_le_one he
  have hsafe := safe_inclusion (singleton_isStrongIndepSet hv) hbound
  rw [closedNeighborSetOfSet_singleton, Finset.card_singleton] at hsafe
  refine ⟨hsafe.1, fun I' hI' ↦ ?_⟩
  have h := hsafe.2 I' hI'
  simpa only [Finset.union_singleton] using h

end LowDegreeReductions

section TwinReduction

variable {V E : Type*}

/-- A *set of twins* `T ⊆ H.verts` consists of pairwise non-adjacent vertices sharing the same open
neighborhood (`main.tex:653, 660`). -/
def IsTwinSet (H : MultiHypergraph V E) (T : Finset V) : Prop :=
  T ⊆ H.verts ∧ ∀ s ∈ T, ∀ t ∈ T, s ≠ t → neighborSet H s = neighborSet H t ∧ ¬ Adj H s t

/-- Characterization of `IsTwinSet H T`. -/
theorem isTwinSet_iff {H : MultiHypergraph V E} {T : Finset V} :
    IsTwinSet H T ↔
      T ⊆ H.verts ∧ ∀ s ∈ T, ∀ t ∈ T, s ≠ t → neighborSet H s = neighborSet H t ∧ ¬ Adj H s t := by
  rfl

/-- Every twin set is a strong independent set. -/
theorem IsTwinSet.isStrongIndepSet {H : MultiHypergraph V E} {T : Finset V} (hT : IsTwinSet H T) :
    IsStrongIndepSet H T := by
  rw [isStrongIndepSet_iff_pairwise_not_adj]
  exact ⟨hT.1, fun s hs t ht hne ↦ (hT.2 s hs t ht hne).2⟩

/-- For any twin `t ∈ T`, the set neighborhood `N(T)` equals `N(t)`. -/
theorem IsTwinSet.neighborSetOfSet_eq {H : MultiHypergraph V E} {T : Finset V}
    (hT : IsTwinSet H T) {t : V} (ht : t ∈ T) :
    neighborSetOfSet H T = neighborSet H t := by
  ext u
  rw [mem_neighborSetOfSet_iff, mem_neighborSet_iff]
  constructor
  · rintro ⟨-, s, hs, hadj⟩
    by_cases hst : s = t
    · exact hst ▸ hadj
    · have hEq : neighborSet H s = neighborSet H t := (hT.2 s hs t ht hst).1
      exact mem_neighborSet_iff.mp (hEq ▸ mem_neighborSet_iff.mpr hadj)
  · intro hadj
    refine ⟨?_, t, ht, hadj⟩
    intro huT
    exact (hT.2 t ht u huT hadj.ne).2 hadj

/-- The minimum degree `δ_T = min_{t ∈ T} d(t)` over a nonempty twin set `T` (`main.tex:661`). -/
noncomputable def minDegreeOn (H : MultiHypergraph V E) (T : Finset V) (hT : T.Nonempty) : ℕ :=
  T.inf' hT H.degree

/-- The minimum degree `minDegreeOn H T hT` is at most the degree of every vertex `t ∈ T`. -/
theorem minDegreeOn_le_degree (H : MultiHypergraph V E) {T : Finset V} (hT : T.Nonempty)
    {t : V} (ht : t ∈ T) : minDegreeOn H T hT ≤ H.degree t :=
  Finset.inf'_le H.degree ht

/-- There exists a twin `t ∈ T` attaining the minimum degree `δ_T = minDegreeOn H T hT`. -/
theorem exists_mem_degree_eq_minDegreeOn (H : MultiHypergraph V E) (T : Finset V)
    (hT : T.Nonempty) : ∃ t ∈ T, H.degree t = minDegreeOn H T hT := by
  obtain ⟨t, ht, hEq⟩ := Finset.exists_mem_eq_inf' hT H.degree
  exact ⟨t, ht, hEq.symm⟩

/-- **Proof-core duality bound for Twins (`main.tex:671-673`)**: for any nonempty twin set `T`, the
incident edges of a minimum-degree twin `t ∈ T` induce an edge cover of `H_{N(T)}` of cardinality
at most `δ_T`, yielding `α(H_{N(T)}) ≤ δ_T`. -/
theorem IsTwinSet.strongIndepNum_trace_neighborSetOfSet_le {H : MultiHypergraph V E}
    {T : Finset V} (hT : IsTwinSet H T) (hne : T.Nonempty) :
    strongIndepNum (trace H (neighborSetOfSet H T)) ≤ minDegreeOn H T hne := by
  classical
  obtain ⟨t, ht, hdeg⟩ := exists_mem_degree_eq_minDegreeOn H T hne
  set NT := neighborSetOfSet H T
  set K : Finset E := (H.incEdges t).filter fun e ↦ e ∈ (trace H NT).edges
  have hKcov : IsEdgeCover (trace H NT) K := by
    rw [isEdgeCover_iff]
    refine ⟨fun e he ↦ (Finset.mem_filter.mp he).2, fun u hu ↦ ?_⟩
    have huNT : u ∈ NT := (mem_trace_verts_iff.mp hu).2
    have huNt : u ∈ neighborSet H t := hT.neighborSetOfSet_eq ht ▸ huNT
    rcases (adj_iff.mp (mem_neighborSet_iff.mp huNt)).2 with ⟨e, heH, hte, hue⟩
    have heTrace : e ∈ (trace H NT).edges := mem_trace_edges_iff.mpr ⟨heH, u, hue, huNT⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨MultiHypergraph.mem_incEdges_iff.mpr ⟨heH, hte⟩, heTrace⟩,
      mem_trace_inc_iff.mpr ⟨heH, hue, huNT⟩⟩
  calc
    strongIndepNum (trace H NT) ≤ #K := strongIndepNum_le_card_of_isEdgeCover hKcov
    _ ≤ #(H.incEdges t) := Finset.card_le_card (Finset.filter_subset _ _)
    _ = H.degree t := (MultiHypergraph.degree_def H t).symm
    _ = minDegreeOn H T hne := hdeg

/-- **Reduction 5 (Twins, `main.tex:659-680`)**: if `T ⊆ H.verts` is a
nonempty set of twins with `δ_T ≤ |T|`, then setting `H' = H - N[T]` yields
`α(H) = α(H') + |T|` and lifts every MIS `I'` of `H'` to an MIS `I = I' ∪ T` of `H` (in
particular, all vertices of `T` belong to an MIS of `H`). -/
theorem reduction_twins [DecidableEq V] {H : MultiHypergraph V E} {T : Finset V}
    (hT : IsTwinSet H T) (hne : T.Nonempty) (hcard : minDegreeOn H T hne ≤ #T) :
    strongIndepNum H = strongIndepNum (deleteVerts H (closedNeighborSetOfSet H T)) + #T ∧
      ∀ I' : Finset V,
        IsMaximumStrongIndepSet (deleteVerts H (closedNeighborSetOfSet H T)) I' →
          IsMaximumStrongIndepSet H (I' ∪ T) := by
  refine safe_inclusion hT.isStrongIndepSet fun I hI ↦ ?_
  by_cases hhit : (I ∩ T).Nonempty
  · obtain ⟨t, ht⟩ := hhit
    rcases Finset.mem_inter.mp ht with ⟨htI, htT⟩
    have hsub : I ∩ closedNeighborSetOfSet H T ⊆ T := by
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huI, huNT⟩
      rcases mem_closedNeighborSetOfSet_iff.mp huNT with huT | ⟨s, hsT, hadj⟩
      · exact huT
      · exfalso
        have huN : u ∈ neighborSet H t := by
          by_cases hst : s = t
          · exact mem_neighborSet_iff.mpr (hst ▸ hadj)
          · exact (hT.2 s hsT t htT hst).1 ▸ mem_neighborSet_iff.mpr hadj
        exact hI.not_adj htI huI (mem_neighborSet_iff.mp huN)
    exact Finset.card_le_card hsub
  · have hdisj : Disjoint I T := Finset.not_nonempty_iff_eq_empty.mp hhit |>
      Finset.disjoint_iff_inter_eq_empty.mpr
    have hsub : I ∩ closedNeighborSetOfSet H T ⊆ neighborSetOfSet H T := by
      intro u hu
      rcases Finset.mem_inter.mp hu with ⟨huI, huNT⟩
      rcases mem_closedNeighborSetOfSet_iff.mp huNT with huT | ⟨s, hsT, hadj⟩
      · exact absurd huT (Finset.disjoint_left.mp hdisj huI)
      · exact mem_neighborSetOfSet_iff.mpr
          ⟨Finset.disjoint_left.mp hdisj huI, s, hsT, hadj⟩
    have htrace_is : IsStrongIndepSet (trace H (neighborSetOfSet H T))
        (I ∩ closedNeighborSetOfSet H T) :=
      isStrongIndepSet_trace_iff.mpr ⟨hI.subset Finset.inter_subset_left, hsub⟩
    calc
      #(I ∩ closedNeighborSetOfSet H T)
          ≤ strongIndepNum (trace H (neighborSetOfSet H T)) := htrace_is.card_le_strongIndepNum
      _ ≤ minDegreeOn H T hne := hT.strongIndepNum_trace_neighborSetOfSet_le hne
      _ ≤ #T := hcard

end TwinReduction

end Papers.arxiv_2602_10781
