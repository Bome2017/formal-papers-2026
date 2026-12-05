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
public import Papers.arxiv_2602_10781.BasicReductions
public import CslibFrontier.Foundations.Combinatorics.Sunflower

/-!
# Data Reductions 6–9, Lemma 1, and the Iterative Reduction Framework

This module formalizes the remaining four exact data reduction rules, Lemma 1, and the iterative
reduction framework from Section 4.2 (`sec:data_reductions`, `main.tex:683-796`) of *Data Reductions
for the Strong Maximum Independent Set Problem in Hypergraphs* (`arXiv:2602.10781`):

- **Definition 1 & Reduction 6 (Sunflower,
  `main.tex:686-702`)**: `IsSunflower`, `sunflowerPetal`, bridge to `Cslib.IsSunflower`
  (`CslibFrontier.Foundations.Combinatorics.Sunflower`), and `reduction_sunflower`.
- **Definition & Reduction 7 (Simplicial Vertex,
  `main.tex:709-731`)**: `IsSimplicial`, `isSimplicial_iff_exists_clique`,
  `simplicialVertex_exists_mis_mem`, `reduction_simplicialVertex`, and
  `reduction_simplicialVertex_of_isSimplicial`.
- **Reduction 8 (Vertex Domination, `main.tex:737-748`)**:
  `Dominates` and `reduction_vertexDomination`.
- **Definition (Child), Lemma 1, & Reduction 9 (Unconfined, `main.tex:750-785`)**: `IsChild`,
  `IsParent`, `lem_unconfined`,
  `IsUnconfinedFrom`, `IsUnconfined`, loop termination step bound `unconfined_step_card_lt`, and
  `reduction_unconfined`.
- **Iterative Reduction Framework (`main.tex:787-796`)**: `ReductionStep`, `ReductionSeq`,
  multi-step soundness (`ReductionSeq.sound`), strict potential decrease
  (`ReductionStep.measure_lt`), and finite termination to an irreducible kernel
  (`ReductionSeq.exists_irreducible`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2602_10781

section SunflowerReduction

variable {V E : Type*}

/-- A nonempty family `S ⊆ H.edges` forms a *sunflower* with *core* `C` if `C = ⋂_{e ∈ S} e` and
every pair of distinct edges `e₁ ≠ e₂ ∈ S` intersects in `C` (`main.tex:686-690`). -/
def IsSunflower (H : MultiHypergraph V E) (S : Finset E) (C : Finset V) : Prop :=
  S ⊆ H.edges ∧ S.Nonempty ∧
    (∀ x : V, x ∈ C ↔ ∀ e ∈ S, x ∈ H.inc e) ∧
    (S : Set E).Pairwise fun e₁ e₂ ↦ ∀ x : V, (x ∈ H.inc e₁ ∧ x ∈ H.inc e₂) ↔ x ∈ C

/-- Characterization of `IsSunflower H S C` using `Finset` intersections under `[DecidableEq V]`. -/
theorem isSunflower_iff [DecidableEq V] {H : MultiHypergraph V E} {S : Finset E} {C : Finset V} :
    IsSunflower H S C ↔
      S ⊆ H.edges ∧ S.Nonempty ∧
        (∀ x : V, x ∈ C ↔ ∀ e ∈ S, x ∈ H.inc e) ∧
        (S : Set E).Pairwise fun e₁ e₂ ↦ H.inc e₁ ∩ H.inc e₂ = C := by
  unfold IsSunflower
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    ext x
    rw [Finset.mem_inter]
    exact h he₁ he₂ hne x
  · intro h e₁ he₁ e₂ he₂ hne x
    rw [← Finset.mem_inter, h he₁ he₂ hne]

/-- The petal `e \ C` of an edge `e` in a sunflower with core `C` (`main.tex:689`). -/
def sunflowerPetal [DecidableEq V] (H : MultiHypergraph V E) (C : Finset V) (e : E) : Finset V :=
  H.inc e \ C

/-- Distinct petals of a sunflower are pairwise disjoint. -/
theorem IsSunflower.pairwise_disjoint_petals [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset E} {C : Finset V} (hS : IsSunflower H S C) :
    (S : Set E).Pairwise fun e₁ e₂ ↦ Disjoint (sunflowerPetal H C e₁) (sunflowerPetal H C e₂) := by
  intro e₁ he₁ e₂ he₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have h1 := Finset.mem_sdiff.mp hx₁
  have h2 := Finset.mem_sdiff.mp hx₂
  exact h1.2 ((hS.2.2.2 he₁ he₂ hne x).mp ⟨h1.1, h2.1⟩)

/-- Bridge to `Cslib.IsSunflower` (`CslibFrontier.Foundations.Combinatorics.Sunflower`): the image
`S.image H.inc` of any hypergraph sunflower with core `C` is a `Cslib.IsSunflower` with core
`C`. -/
theorem IsSunflower.toCslib [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset E} {C : Finset V} (hS : IsSunflower H S C) :
    Cslib.IsSunflower (S.image H.inc) C := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
    intro x hx
    exact (hS.2.2.1 x).mp hx e he
  · intro s hs t ht hst
    rcases Finset.mem_image.mp hs with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp ht with ⟨e₂, he₂, rfl⟩
    have hne : e₁ ≠ e₂ := fun h ↦ hst (congrArg H.inc h)
    exact ((isSunflower_iff.mp hS).2.2.2 he₁ he₂ hne)

/-- Every vertex in the core of a sunflower belongs to `H.verts`. -/
theorem IsSunflower.core_subset_verts {H : MultiHypergraph V E} {S : Finset E} {C : Finset V}
    (hS : IsSunflower H S C) : C ⊆ H.verts := by
  obtain ⟨e₀, he₀⟩ := hS.2.1
  intro x hx
  exact H.inc_subset_verts (hS.1 he₀) ((hS.2.2.1 x).mp hx e₀ he₀)

/-- All vertices in the core of a sunflower are contained in a common hyperedge, hence form a
clique (`main.tex:698`). -/
theorem IsSunflower.core_isClique {H : MultiHypergraph V E} {S : Finset E} {C : Finset V}
    (hS : IsSunflower H S C) : IsClique H C := by
  obtain ⟨e₀, he₀⟩ := hS.2.1
  exact (isClique_inc (hS.1 he₀)).subset fun x hx ↦ (hS.2.2.1 x).mp hx e₀ he₀

/-- **Reduction 6 (Sunflower, `main.tex:693-702`)**: if `S` is a
sunflower in `H` with core `C` whose vertices all share the same incident edges, then for any
chosen core vertex `v ∈ C`, excluding `C \ {v}` yields `H' = H - (C \ {v})` with `α(H) = α(H')`
and every MIS `I'` of `H'` is an MIS of `H`. -/
theorem reduction_sunflower [DecidableEq V] {H : MultiHypergraph V E} {S : Finset E}
    {C : Finset V} (hS : IsSunflower H S C)
    (hinc : ∀ u ∈ C, ∀ w ∈ C, H.incEdges u = H.incEdges w) {v : V} (hv : v ∈ C) :
    strongIndepNum H = strongIndepNum (deleteVerts H (C.erase v)) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H (C.erase v)) I' →
        IsMaximumStrongIndepSet H I' := by
  refine safe_exclusion ?_
  obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
  by_cases hhit : (I ∩ C.erase v).Nonempty
  · obtain ⟨u, hu⟩ := hhit
    rcases Finset.mem_inter.mp hu with ⟨huI, huCe⟩
    rcases Finset.mem_erase.mp huCe with ⟨huv, huC⟩
    have hvI : v ∉ I := by
      intro hvI'
      have hcard1 : #(I ∩ C) ≤ 1 :=
        hImis.isStrongIndepSet.card_inter_clique_le_one hS.core_isClique
      exact huv (Finset.card_le_one.mp hcard1
        u (Finset.mem_inter.mpr ⟨huI, huC⟩) v (Finset.mem_inter.mpr ⟨hvI', hv⟩))
    have hno : ∀ w ∈ I.erase u, ¬ Adj H v w := by
      intro w hw hadj
      rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
      rcases (adj_iff.mp hadj).2 with ⟨e, heH, hve, hwe⟩
      have hev : e ∈ H.incEdges v := MultiHypergraph.mem_incEdges_iff.mpr ⟨heH, hve⟩
      have heu : e ∈ H.incEdges u := (hinc u huC v hv).symm ▸ hev
      have hue : u ∈ H.inc e := (MultiHypergraph.mem_incEdges_iff.mp heu).2
      exact hwu (hImis.isStrongIndepSet.eq_of_mem_inc heH hwI huI hwe hue)
    have hIstar : IsStrongIndepSet H (insert v (I.erase u)) :=
      (hImis.isStrongIndepSet.subset (Finset.erase_subset u I)).insert (hS.core_subset_verts hv) hno
    have hv_not : v ∉ I.erase u := fun h ↦ hvI (Finset.mem_of_mem_erase h)
    have hcard_star : #(insert v (I.erase u)) = strongIndepNum H := by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem huI]
      have hpos : 0 < #I := Finset.card_pos.mpr ⟨u, huI⟩
      omega
    have hdisj : Disjoint (insert v (I.erase u)) (C.erase v) := by
      refine Finset.disjoint_left.mpr fun x hx hxC ↦ ?_
      rcases Finset.mem_erase.mp hxC with ⟨hxv, hxC'⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hxv rfl
      · rcases Finset.mem_erase.mp hx' with ⟨hxu, hxI⟩
        have hcard1 : #(I ∩ C) ≤ 1 :=
          hImis.isStrongIndepSet.card_inter_clique_le_one hS.core_isClique
        exact hxu (Finset.card_le_one.mp hcard1
          x (Finset.mem_inter.mpr ⟨hxI, hxC'⟩) u (Finset.mem_inter.mpr ⟨huI, huC⟩))
    exact ⟨insert v (I.erase u),
      isMaximumStrongIndepSet_iff_card_eq.mpr ⟨hIstar, hcard_star⟩, hdisj⟩
  · exact ⟨I, hImis, Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hhit)⟩

end SunflowerReduction

section SimplicialVertexReduction

variable {V E : Type*}

/-- A vertex `v ∈ H.verts` is *simplicial* if its open neighborhood `N(v)` forms a clique in `H`
(`main.tex:709-711`). -/
def IsSimplicial (H : MultiHypergraph V E) (v : V) : Prop :=
  v ∈ H.verts ∧ IsClique H (neighborSet H v)

/-- Characterization of `IsSimplicial H v`. -/
theorem isSimplicial_iff {H : MultiHypergraph V E} {v : V} :
    IsSimplicial H v ↔ v ∈ H.verts ∧ IsClique H (neighborSet H v) := by rfl

/-- Characterization matching the source definition (`main.tex:710`): `v` is simplicial iff
`v ∈ H.verts` and there exists a clique `C` with `C ∩ N(v) = N(v)`. -/
theorem isSimplicial_iff_exists_clique [DecidableEq V] {H : MultiHypergraph V E} {v : V} :
    IsSimplicial H v ↔
      v ∈ H.verts ∧ ∃ C : Finset V, IsClique H C ∧ C ∩ neighborSet H v = neighborSet H v := by
  unfold IsSimplicial
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨neighborSet H v, h, Finset.inter_self _⟩
  · rintro ⟨C, hC, hEq⟩
    exact hC.subset (Finset.inter_eq_right.mp hEq)

/-- The closed neighborhood `N[v]` of a simplicial vertex `v` is a clique (`main.tex:720`). -/
theorem IsSimplicial.closedNeighborSet_isClique {H : MultiHypergraph V E} {v : V}
    (hsimp : IsSimplicial H v) : IsClique H (closedNeighborSet H v) := by
  rw [isClique_iff]
  refine ⟨closedNeighborSet_subset_verts hsimp.1, fun x hx y hy hne ↦ ?_⟩
  rcases mem_closedNeighborSet_iff.mp hx with rfl | hxN <;>
    rcases mem_closedNeighborSet_iff.mp hy with rfl | hyN
  · exact absurd rfl hne
  · exact hyN
  · exact hxN.symm
  · exact hsimp.2.adj_of_ne (mem_neighborSet_iff.mpr hxN) (mem_neighborSet_iff.mpr hyN) hne

/-- Every simplicial vertex belongs to some maximum strong independent set of `H`
(`main.tex:721-729`). -/
theorem simplicialVertex_exists_mis_mem {H : MultiHypergraph V E} {v : V}
    (hsimp : IsSimplicial H v) : ∃ I : Finset V, IsMaximumStrongIndepSet H I ∧ v ∈ I := by
  classical
  obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
  by_cases hvI : v ∈ I
  · exact ⟨I, hImis, hvI⟩
  · by_cases hhit : (I ∩ neighborSet H v).Nonempty
    · obtain ⟨u, hu⟩ := hhit
      rcases Finset.mem_inter.mp hu with ⟨huI, huN⟩
      have hno : ∀ w ∈ I.erase u, ¬ Adj H v w := by
        intro w hw hadj
        rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
        have hcard1 : #(I ∩ neighborSet H v) ≤ 1 :=
          hImis.isStrongIndepSet.card_inter_clique_le_one hsimp.2
        exact hwu (Finset.card_le_one.mp hcard1
          w (Finset.mem_inter.mpr ⟨hwI, mem_neighborSet_iff.mpr hadj⟩)
          u (Finset.mem_inter.mpr ⟨huI, huN⟩))
      have hIstar : IsStrongIndepSet H (insert v (I.erase u)) :=
        (hImis.isStrongIndepSet.subset (Finset.erase_subset u I)).insert hsimp.1 hno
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
      have hins : IsStrongIndepSet H (insert v I) := hImis.isStrongIndepSet.insert hsimp.1 hno
      have hle : #(insert v I) ≤ #I := hImis.le_card hins
      rw [Finset.card_insert_of_notMem hvI] at hle
      omega

/-- **Reduction 7 (Simplicial Vertex, `main.tex:714-731`)**:
for a simplicial vertex `v ∈ H.verts`, removing `N[v]` yields `α(H) = α(H - N[v]) + 1` and lifts
every MIS `I'` of `H - N[v]` to `insert v I'`. -/
theorem reduction_simplicialVertex_of_isSimplicial [DecidableEq V] {H : MultiHypergraph V E}
    {v : V} (hsimp : IsSimplicial H v) :
    strongIndepNum H = strongIndepNum (deleteVerts H (closedNeighborSet H v)) + 1 ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H (closedNeighborSet H v)) I' →
        IsMaximumStrongIndepSet H (insert v I') := by
  have hbound : ∀ I : Finset V, IsStrongIndepSet H I →
      #(I ∩ closedNeighborSetOfSet H {v}) ≤ #({v} : Finset V) := by
    intro I hI
    rw [closedNeighborSetOfSet_singleton, Finset.card_singleton]
    exact hI.card_inter_clique_le_one hsimp.closedNeighborSet_isClique
  have hsafe := safe_inclusion (singleton_isStrongIndepSet hsimp.1) hbound
  rw [closedNeighborSetOfSet_singleton, Finset.card_singleton] at hsafe
  refine ⟨hsafe.1, fun I' hI' ↦ ?_⟩
  have h := hsafe.2 I' hI'
  simpa only [Finset.union_singleton] using h

/-- **Reduction 7 (Simplicial Vertex, explicit clique form,
`main.tex:714-717`)**: if `C` is a clique and `v ∈ H.verts` satisfies `N(v) = C`, then
`H' = H - (C ∪ {v})` satisfies `α(H) = α(H') + 1` and lifts every MIS `I'` of `H'` to
`I = insert v I'`. -/
theorem reduction_simplicialVertex [DecidableEq V] {H : MultiHypergraph V E}
    {C : Finset V} {v : V} (hv : v ∈ H.verts) (hC : IsClique H C) (hN : neighborSet H v = C) :
    strongIndepNum H = strongIndepNum (deleteVerts H (insert v C)) + 1 ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H (insert v C)) I' →
        IsMaximumStrongIndepSet H (insert v I') := by
  have hsimp : IsSimplicial H v := ⟨hv, hN.symm ▸ hC⟩
  have hEq : closedNeighborSet H v = insert v C := by
    rw [closedNeighborSet_eq_insert, hN]
  simpa only [hEq] using reduction_simplicialVertex_of_isSimplicial hsimp

end SimplicialVertexReduction

section VertexDominationReduction

variable {V E : Type*}

/-- For two adjacent vertices `u, v`, `u` *dominates* `v` if `N[v] ⊆ N[u]` (`main.tex:739`). -/
def Dominates (H : MultiHypergraph V E) (u v : V) : Prop :=
  Adj H u v ∧ closedNeighborSet H v ⊆ closedNeighborSet H u

/-- Characterization of vertex domination `Dominates H u v`. -/
theorem dominates_iff {H : MultiHypergraph V E} {u v : V} :
    Dominates H u v ↔ Adj H u v ∧ closedNeighborSet H v ⊆ closedNeighborSet H u := by rfl

/-- **Reduction 8 (Vertex Domination, `main.tex:740-748`)**: if two
adjacent vertices `u, v` satisfy `N[v] ⊆ N[u]`, then excluding `u` yields `H' = H - u` with
strictly fewer vertices, `α(H) = α(H')`, and every MIS `I'` of `H'` is an MIS of `H`. -/
theorem reduction_vertexDomination {H : MultiHypergraph V E} {u v : V}
    (hdom : Dominates H u v) :
    #(deleteVert H u).verts < #H.verts ∧
      strongIndepNum H = strongIndepNum (deleteVert H u) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVert H u) I' →
        IsMaximumStrongIndepSet H I' := by
  classical
  have huV : u ∈ H.verts := hdom.1.mem_verts_left
  have hvV : v ∈ H.verts := hdom.1.mem_verts_right
  have hlt : #(deleteVert H u).verts < #H.verts := by
    rw [deleteVert_eq_deleteVerts_singleton]
    exact card_deleteVerts_verts_lt huV (Finset.mem_singleton_self u)
  have hsafe : strongIndepNum H = strongIndepNum (deleteVerts H {u}) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H {u}) I' →
        IsMaximumStrongIndepSet H I' := by
    refine safe_exclusion ?_
    obtain ⟨I, hImis, hIcard⟩ := exists_isMaximumStrongIndepSet H
    by_cases huI : u ∈ I
    · have hvI : v ∉ I := fun hvI' ↦ hImis.isStrongIndepSet.not_adj huI hvI' hdom.1
      have hno : ∀ w ∈ I.erase u, ¬ Adj H v w := by
        intro w hw hadj
        rcases Finset.mem_erase.mp hw with ⟨hwu, hwI⟩
        have hwNu : w ∈ closedNeighborSet H u :=
          hdom.2 (mem_closedNeighborSet_iff.mpr (Or.inr hadj))
        rcases mem_closedNeighborSet_iff.mp hwNu with rfl | hadj_uw
        · exact hwu rfl
        · exact hImis.isStrongIndepSet.not_adj huI hwI hadj_uw
      have hIstar : IsStrongIndepSet H (insert v (I.erase u)) :=
        (hImis.isStrongIndepSet.subset (Finset.erase_subset u I)).insert hvV hno
      have hv_not : v ∉ I.erase u := fun h ↦ hvI (Finset.mem_of_mem_erase h)
      have hcard_star : #(insert v (I.erase u)) = strongIndepNum H := by
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem huI]
        have hpos : 0 < #I := Finset.card_pos.mpr ⟨u, huI⟩
        omega
      have hu_not : u ∉ insert v (I.erase u) := by
        simp [hdom.1.ne]
      exact ⟨insert v (I.erase u),
        isMaximumStrongIndepSet_iff_card_eq.mpr ⟨hIstar, hcard_star⟩,
        Finset.disjoint_singleton_right.mpr hu_not⟩
    · exact ⟨I, hImis, Finset.disjoint_singleton_right.mpr huI⟩
  rw [← deleteVert_eq_deleteVerts_singleton] at hsafe
  exact ⟨hlt, hsafe⟩

end VertexDominationReduction

section UnconfinedReduction

variable {V E : Type*}

/-- Given a vertex set `S`, a vertex `u ∈ N(S)` is a *child* of `S` if it has exactly one neighbor
in `S`, i.e., `|N(u) ∩ S| = 1` (`main.tex:756-758`). -/
def IsChild [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V) (u : V) : Prop :=
  u ∈ neighborSetOfSet H S ∧ #(neighborSet H u ∩ S) = 1

/-- The unique neighbor `s ∈ N(u) ∩ S` of a child `u` of `S` is called its *parent*
(`main.tex:757-758`). -/
def IsParent [DecidableEq V] (H : MultiHypergraph V E) (S : Finset V) (u s : V) : Prop :=
  IsChild H S u ∧ s ∈ neighborSet H u ∩ S

/-- Characterization of `IsChild H S u`. -/
theorem isChild_iff [DecidableEq V] {H : MultiHypergraph V E} {S : Finset V} {u : V} :
    IsChild H S u ↔ u ∈ neighborSetOfSet H S ∧ #(neighborSet H u ∩ S) = 1 := by rfl

/-- Every child `u` of `S` has a unique parent `s ∈ S`. -/
theorem IsChild.exists_unique_parent [DecidableEq V] {H : MultiHypergraph V E} {S : Finset V}
    {u : V} (hu : IsChild H S u) :
    ∃! s : V, s ∈ S ∧ Adj H u s := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hu.2
  have hs_mem : s ∈ neighborSet H u ∩ S := hs ▸ Finset.mem_singleton_self s
  refine ⟨s, ⟨(Finset.mem_inter.mp hs_mem).2,
      mem_neighborSet_iff.mp (Finset.mem_inter.mp hs_mem).1⟩,
    fun t ⟨htS, htAdj⟩ ↦ ?_⟩
  have ht_mem : t ∈ neighborSet H u ∩ S :=
    Finset.mem_inter.mpr ⟨mem_neighborSet_iff.mpr htAdj, htS⟩
  rw [hs, Finset.mem_singleton] at ht_mem
  exact ht_mem

/-- **Lemma 1 (`\label{lem:unconfined}`, `main.tex:760-766`)**: if `S` is contained in every
maximum strong independent set of `H` (in particular, `S` is a strong independent set), then every
maximum strong independent set `I` of `H` contains at least one vertex `v ∈ N(u) \ N[S]` for each
child `u` of `S`. -/
theorem lem_unconfined [DecidableEq V] {H : MultiHypergraph V E} {S : Finset V}
    (hall : ∀ I : Finset V, IsMaximumStrongIndepSet H I → S ⊆ I)
    {I : Finset V} (hI : IsMaximumStrongIndepSet H I) {u : V} (hu : IsChild H S u) :
    (I ∩ (neighborSet H u \ closedNeighborSetOfSet H S)).Nonempty := by
  by_contra hemp
  have hdisj : Disjoint I (neighborSet H u \ closedNeighborSetOfSet H S) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
  obtain ⟨u', ⟨hu'S, hadj_uu'⟩, huniq⟩ := hu.exists_unique_parent
  have hSI : S ⊆ I := hall I hI
  have hu'I : u' ∈ I := hSI hu'S
  have huV : u ∈ H.verts := neighborSetOfSet_subset_verts H S hu.1
  have huI : u ∉ I := fun huI' ↦ hI.isStrongIndepSet.not_adj huI' hu'I hadj_uu'
  have hno : ∀ w ∈ I.erase u', ¬ Adj H u w := by
    intro w hw hadj_uw
    rcases Finset.mem_erase.mp hw with ⟨hwu', hwI⟩
    by_cases hwNS : w ∈ closedNeighborSetOfSet H S
    · rcases mem_closedNeighborSetOfSet_iff.mp hwNS with hwS | ⟨s, hsS, hadj_sw⟩
      · exact hwu' (huniq w ⟨hwS, hadj_uw⟩)
      · exact hI.isStrongIndepSet.not_adj (hSI hsS) hwI hadj_sw
    · exact Finset.disjoint_left.mp hdisj hwI
        (Finset.mem_sdiff.mpr ⟨mem_neighborSet_iff.mpr hadj_uw, hwNS⟩)
  have hI' : IsStrongIndepSet H (insert u (I.erase u')) :=
    (hI.isStrongIndepSet.subset (Finset.erase_subset u' I)).insert huV hno
  have hu_not : u ∉ I.erase u' := fun h ↦ huI (Finset.mem_of_mem_erase h)
  have hcard' : #(insert u (I.erase u')) = strongIndepNum H := by
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_erase_of_mem hu'I,
      hI.card_eq_strongIndepNum]
    have hpos : 0 < strongIndepNum H := by
      rw [← hI.card_eq_strongIndepNum]
      exact Finset.card_pos.mpr ⟨u', hu'I⟩
    omega
  have hI'mis : IsMaximumStrongIndepSet H (insert u (I.erase u')) :=
    isMaximumStrongIndepSet_iff_card_eq.mpr ⟨hI', hcard'⟩
  have hu'_in_I' : u' ∈ insert u (I.erase u') := hall _ hI'mis hu'S
  rcases Finset.mem_insert.mp hu'_in_I' with hEq | hmem
  · exact hadj_uu'.ne hEq.symm
  · exact (Finset.mem_erase.mp hmem).1 rfl

/-- Inductive trace of the Unconfined Reduction algorithm (`main.tex:768-783`): starting from a
vertex set `S`, repeated applications of step
2(c) (`N(u) \ N[S] = {w}`, `S ← S ∪ {w}`) reach a child `u` satisfying step 2(a)
(`N(u) \ N[S] = ∅`). -/
inductive IsUnconfinedFrom [DecidableEq V] (H : MultiHypergraph V E) : Finset V → Prop
  | empty {S : Finset V} {u : V} (hu : IsChild H S u)
      (hempty : neighborSet H u \ closedNeighborSetOfSet H S = ∅) :
      IsUnconfinedFrom H S
  | step {S : Finset V} {u w : V} (hu : IsChild H S u)
      (hsingle : neighborSet H u \ closedNeighborSetOfSet H S = {w})
      (hnext : IsUnconfinedFrom H (insert w S)) :
      IsUnconfinedFrom H S

/-- A vertex `v ∈ H.verts` is *unconfined* if the unconfined reduction algorithm starting at
`S = {v}` reaches condition 2(a) (`main.tex:769-780`). -/
def IsUnconfined [DecidableEq V] (H : MultiHypergraph V E) (v : V) : Prop :=
  v ∈ H.verts ∧ IsUnconfinedFrom H {v}

/-- Characterization of `IsUnconfined H v`. -/
theorem isUnconfined_iff [DecidableEq V] {H : MultiHypergraph V E} {v : V} :
    IsUnconfined H v ↔ v ∈ H.verts ∧ IsUnconfinedFrom H {v} := by rfl

/-- Each step 2(c) extension of a strong independent set `S` produces a strictly larger strong
independent set `insert w S ⊆ H.verts`, guaranteeing termination in at most `#H.verts` steps
(`main.tex:776`). -/
theorem unconfined_step_preserves_and_grows [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} {u w : V} (hS : IsStrongIndepSet H S)
    (hsingle : neighborSet H u \ closedNeighborSetOfSet H S = {w}) :
    IsStrongIndepSet H (insert w S) ∧ #S < #(insert w S) ∧ #(insert w S) ≤ #H.verts := by
  have hw_mem : w ∈ neighborSet H u \ closedNeighborSetOfSet H S :=
    hsingle ▸ Finset.mem_singleton_self w
  rcases Finset.mem_sdiff.mp hw_mem with ⟨hwN, hwNS⟩
  have hwV : w ∈ H.verts := neighborSet_subset_verts H u hwN
  have hwS : w ∉ S := fun h ↦ hwNS (subset_closedNeighborSetOfSet H S h)
  have hno : ∀ s ∈ S, ¬ Adj H w s := fun s hs hadj ↦
    hwNS (mem_closedNeighborSetOfSet_iff.mpr (Or.inr ⟨s, hs, hadj.symm⟩))
  have hins : IsStrongIndepSet H (insert w S) := hS.insert hwV hno
  refine ⟨hins, ?_, Finset.card_le_card hins.subset_verts⟩
  rw [Finset.card_insert_of_notMem hwS]
  omega

/-- Soundness invariant of the unconfined search: if `S` is a strong independent set satisfying
`IsUnconfinedFrom H S`, then `S` cannot be contained in every maximum strong independent set of
`H` (`main.tex:779, 785`). -/
theorem IsUnconfinedFrom.not_forall_subset_mis [DecidableEq V] {H : MultiHypergraph V E}
    {S : Finset V} (hunc : IsUnconfinedFrom H S) (hS : IsStrongIndepSet H S) :
    ¬ ∀ I : Finset V, IsMaximumStrongIndepSet H I → S ⊆ I := by
  induction hunc with
  | empty hu hempty =>
    intro hall
    obtain ⟨I, hImis, -⟩ := exists_isMaximumStrongIndepSet H
    have hne := lem_unconfined hall hImis hu
    rw [hempty, Finset.inter_empty] at hne
    exact Finset.not_nonempty_empty hne
  | @step S u w hu hsingle _ ih =>
    intro hall
    have hgrow := unconfined_step_preserves_and_grows hS hsingle
    refine ih hgrow.1 fun I hImis ↦ ?_
    have hne := lem_unconfined hall hImis hu
    rw [hsingle] at hne
    obtain ⟨x, hx⟩ := hne
    rcases Finset.mem_inter.mp hx with ⟨hxI, hxw⟩
    rw [Finset.mem_singleton.mp hxw] at hxI
    exact Finset.insert_subset hxI (hall I hImis)

/-- Every unconfined vertex is omitted by at least one maximum strong independent set of `H`
(`main.tex:779, 785`). -/
theorem unconfined_exists_mis_notMem [DecidableEq V] {H : MultiHypergraph V E} {v : V}
    (hunc : IsUnconfined H v) : ∃ I : Finset V, IsMaximumStrongIndepSet H I ∧ v ∉ I := by
  have hnot := hunc.2.not_forall_subset_mis (singleton_isStrongIndepSet hunc.1)
  push Not at hnot
  obtain ⟨I, hImis, hnsub⟩ := hnot
  exact ⟨I, hImis, fun hvI ↦ hnsub (Finset.singleton_subset_iff.mpr hvI)⟩

/-- **Reduction 9 (Unconfined, `main.tex:768-785`)**: any unconfined
vertex `v` can be excluded, yielding `H' = H - v` with strictly fewer vertices, `α(H) = α(H')`,
and every MIS `I'` of `H'` is an MIS of `H`. -/
theorem reduction_unconfined [DecidableEq V] {H : MultiHypergraph V E} {v : V}
    (hunc : IsUnconfined H v) :
    #(deleteVert H v).verts < #H.verts ∧
      strongIndepNum H = strongIndepNum (deleteVert H v) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVert H v) I' →
        IsMaximumStrongIndepSet H I' := by
  have hlt : #(deleteVert H v).verts < #H.verts := by
    rw [deleteVert_eq_deleteVerts_singleton]
    exact card_deleteVerts_verts_lt hunc.1 (Finset.mem_singleton_self v)
  have hsafe : strongIndepNum H = strongIndepNum (deleteVerts H {v}) ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet (deleteVerts H {v}) I' →
        IsMaximumStrongIndepSet H I' := by
    refine safe_exclusion ?_
    obtain ⟨I, hImis, hvI⟩ := unconfined_exists_mis_notMem hunc
    exact ⟨I, hImis, Finset.disjoint_singleton_right.mpr hvI⟩
  rw [← deleteVert_eq_deleteVerts_singleton] at hsafe
  exact ⟨hlt, hsafe⟩

end UnconfinedReduction

section ReductionFramework

variable {V E : Type*}

/-- One exact reduction step `H → H'` with forced independent-set vertices `F` from the nine rules
of Section 4.2 (`main.tex:787-796`). For Reduction 6 (Sunflower), `#C ≥ 2` ensures at least one
core vertex is removed so the step strictly shrinks the hypergraph. -/
inductive ReductionStep [DecidableEq V] :
    MultiHypergraph V E → MultiHypergraph V E → Finset V → Prop
  | sizeOneEdge {H : MultiHypergraph V E} {e : E}
      (he : e ∈ H.edges) (hcard : #(H.inc e) = 1) :
      ReductionStep H (deleteEdge H e) ∅
  | edgeDomination {H : MultiHypergraph V E} {e₁ e₂ : E}
      (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂)
      (hsub : H.inc e₁ ⊆ H.inc e₂) :
      ReductionStep H (deleteEdge H e₁) ∅
  | degreeZero {H : MultiHypergraph V E} {v : V}
      (hv : v ∈ H.verts) (hd : H.degree v = 0) :
      ReductionStep H (deleteVert H v) {v}
  | degreeOne {H : MultiHypergraph V E} {v : V}
      (hv : v ∈ H.verts) (hd : H.degree v = 1) :
      ReductionStep H (deleteVerts H (closedNeighborSet H v)) {v}
  | twins {H : MultiHypergraph V E} {T : Finset V}
      (hT : IsTwinSet H T) (hne : T.Nonempty) (hcard : minDegreeOn H T hne ≤ #T) :
      ReductionStep H (deleteVerts H (closedNeighborSetOfSet H T)) T
  | sunflower {H : MultiHypergraph V E} {S : Finset E} {C : Finset V} {v : V}
      (hS : IsSunflower H S C) (hinc : ∀ u ∈ C, ∀ w ∈ C, H.incEdges u = H.incEdges w)
      (hv : v ∈ C) (hC2 : 2 ≤ #C) :
      ReductionStep H (deleteVerts H (C.erase v)) ∅
  | simplicial {H : MultiHypergraph V E} {C : Finset V} {v : V}
      (hv : v ∈ H.verts) (hC : IsClique H C) (hN : neighborSet H v = C) :
      ReductionStep H (deleteVerts H (insert v C)) {v}
  | vertexDomination {H : MultiHypergraph V E} {u v : V}
      (hdom : Dominates H u v) :
      ReductionStep H (deleteVert H u) ∅
  | unconfined {H : MultiHypergraph V E} {v : V}
      (hunc : IsUnconfined H v) :
      ReductionStep H (deleteVert H v) ∅

/-- Every single reduction step preserves `α` up to `#F`, keeps `F` disjoint from `H'.verts`, and
lifts every MIS `I'` of `H'` to an MIS `I' ∪ F` of `H` (`main.tex:599-600, 787-796`). -/
theorem ReductionStep.sound [DecidableEq V] {H H' : MultiHypergraph V E} {F : Finset V}
    (hstep : ReductionStep H H' F) :
    Disjoint F H'.verts ∧
      strongIndepNum H = strongIndepNum H' + #F ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet H' I' → IsMaximumStrongIndepSet H (I' ∪ F) := by
  cases hstep with
  | sizeOneEdge he hcard =>
    obtain ⟨_, hα, hlift⟩ := reduction_sizeOneEdge he hcard
    exact ⟨Finset.disjoint_empty_left _, by simpa using hα.symm,
      fun I' hI' ↦ by simpa using (hlift I').mp hI'⟩
  | edgeDomination he₁ he₂ hne hsub =>
    obtain ⟨_, hα, hlift⟩ := reduction_edgeDomination he₁ he₂ hne hsub
    exact ⟨Finset.disjoint_empty_left _, by simpa using hα,
      fun I' hI' ↦ by simpa using (hlift I').mp hI'⟩
  | degreeZero hv hd =>
    obtain ⟨hα, hlift⟩ := reduction_degreeZero hv hd
    refine ⟨Finset.disjoint_singleton_left.mpr fun h ↦ (mem_deleteVert_verts_iff.mp h).2 rfl,
      by simpa using hα, fun I' hI' ↦ by simpa only [Finset.union_singleton] using hlift I' hI'⟩
  | degreeOne hv hd =>
    obtain ⟨hα, hlift⟩ := reduction_degreeOne hv hd
    refine ⟨Finset.disjoint_singleton_left.mpr fun h ↦
        (mem_deleteVerts_verts_iff.mp h).2 (mem_closedNeighborSet_self H _),
      by simpa using hα, fun I' hI' ↦ by simpa only [Finset.union_singleton] using hlift I' hI'⟩
  | twins hT hne hcard =>
    obtain ⟨hα, hlift⟩ := reduction_twins hT hne hcard
    refine ⟨Finset.disjoint_left.mpr fun t ht hmem ↦
        (mem_deleteVerts_verts_iff.mp hmem).2 (subset_closedNeighborSetOfSet H _ ht),
      hα, hlift⟩
  | sunflower hS hinc hv _ =>
    obtain ⟨hα, hlift⟩ := reduction_sunflower hS hinc hv
    exact ⟨Finset.disjoint_empty_left _, by simpa using hα,
      fun I' hI' ↦ by simpa using hlift I' hI'⟩
  | simplicial hv hC hN =>
    obtain ⟨hα, hlift⟩ := reduction_simplicialVertex hv hC hN
    refine ⟨Finset.disjoint_singleton_left.mpr fun h ↦
        (mem_deleteVerts_verts_iff.mp h).2 (Finset.mem_insert_self _ _),
      by simpa using hα, fun I' hI' ↦ by simpa only [Finset.union_singleton] using hlift I' hI'⟩
  | vertexDomination hdom =>
    obtain ⟨_, hα, hlift⟩ := reduction_vertexDomination hdom
    exact ⟨Finset.disjoint_empty_left _, by simpa using hα,
      fun I' hI' ↦ by simpa using hlift I' hI'⟩
  | unconfined hunc =>
    obtain ⟨_, hα, hlift⟩ := reduction_unconfined hunc
    exact ⟨Finset.disjoint_empty_left _, by simpa using hα,
      fun I' hI' ↦ by simpa using hlift I' hI'⟩

/-- Every single reduction step strictly decreases the termination potential `#H.verts + #H.edges`
(`main.tex:788-789`). -/
theorem ReductionStep.measure_lt [DecidableEq V] {H H' : MultiHypergraph V E} {F : Finset V}
    (hstep : ReductionStep H H' F) :
    #H'.verts + #H'.edges < #H.verts + #H.edges := by
  cases hstep with
  | sizeOneEdge he _ =>
    have := card_deleteEdge_edges_lt he
    rw [deleteEdge_verts]
    omega
  | edgeDomination he₁ _ _ _ =>
    have := card_deleteEdge_edges_lt he₁
    rw [deleteEdge_verts]
    omega
  | @degreeZero v hv _ =>
    rw [deleteVert_eq_deleteVerts_singleton]
    have h1 := card_deleteVerts_verts_lt hv (Finset.mem_singleton_self v)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H {v})
    omega
  | @degreeOne v hv _ =>
    have h1 := card_deleteVerts_verts_lt hv (mem_closedNeighborSet_self H v)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H (closedNeighborSet H v))
    omega
  | twins hT hne _ =>
    obtain ⟨t, ht⟩ := hne
    have h1 := card_deleteVerts_verts_lt (hT.isStrongIndepSet.subset_verts ht)
      (subset_closedNeighborSetOfSet H F ht)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H (closedNeighborSetOfSet H F))
    omega
  | @sunflower _ C v hS _ hv hC2 =>
    have hpos : 0 < #(C.erase v) := by
      rw [Finset.card_erase_of_mem hv]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have h1 := card_deleteVerts_verts_lt (hS.core_subset_verts (Finset.mem_of_mem_erase hu)) hu
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H (C.erase v))
    omega
  | @simplicial C v hv _ _ =>
    have h1 := card_deleteVerts_verts_lt hv (Finset.mem_insert_self v C)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H (insert v C))
    omega
  | @vertexDomination u _ hdom =>
    rw [deleteVert_eq_deleteVerts_singleton]
    have h1 := card_deleteVerts_verts_lt hdom.1.mem_verts_left (Finset.mem_singleton_self u)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H {u})
    omega
  | @unconfined v hunc =>
    rw [deleteVert_eq_deleteVerts_singleton]
    have h1 := card_deleteVerts_verts_lt hunc.1 (Finset.mem_singleton_self v)
    have h2 := Finset.card_le_card (deleteVerts_edges_subset H {v})
    omega

/-- Multi-step reduction sequence `H →* H'` accumulating the forced independent-set vertices `F`
(`main.tex:787-796`). -/
inductive ReductionSeq [DecidableEq V] :
    MultiHypergraph V E → MultiHypergraph V E → Finset V → Prop
  | refl (H : MultiHypergraph V E) : ReductionSeq H H ∅
  | step {H H₁ H₂ : MultiHypergraph V E} {F₁ F₂ : Finset V}
      (h₁ : ReductionStep H H₁ F₁) (h₂ : ReductionSeq H₁ H₂ F₂) :
      ReductionSeq H H₂ (F₂ ∪ F₁)

/-- Every reduction step shrinks the vertex set (`H'.verts ⊆ H.verts`). -/
theorem ReductionStep.verts_subset [DecidableEq V] {H H' : MultiHypergraph V E} {F : Finset V}
    (hstep : ReductionStep H H' F) : H'.verts ⊆ H.verts := by
  cases hstep with
  | sizeOneEdge _ _ | edgeDomination _ _ _ _ =>
    rw [deleteEdge_verts]
  | degreeZero _ _ | vertexDomination _ | unconfined _ =>
    rw [deleteVert_eq_deleteVerts_singleton]
    exact deleteVerts_verts_subset _ _
  | degreeOne _ _ | twins _ _ _ | sunflower _ _ _ _ | simplicial _ _ _ =>
    exact deleteVerts_verts_subset _ _

/-- Every multi-step reduction sequence keeps forced vertices inside `H.verts` and disjoint from
`H'.verts`, satisfies `H'.verts ⊆ H.verts`, preserves `α(H) = α(H') + #F`, and lifts every MIS
`I'` of `H'` to an MIS `I' ∪ F` of `H` (`main.tex:599-600, 787-796`). -/
theorem ReductionSeq.sound [DecidableEq V] {H H' : MultiHypergraph V E} {F : Finset V}
    (hseq : ReductionSeq H H' F) :
    H'.verts ⊆ H.verts ∧ F ⊆ H.verts ∧ Disjoint F H'.verts ∧
      strongIndepNum H = strongIndepNum H' + #F ∧
      ∀ I' : Finset V, IsMaximumStrongIndepSet H' I' → IsMaximumStrongIndepSet H (I' ∪ F) := by
  induction hseq with
  | refl H =>
    exact ⟨Finset.Subset.rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
      by simp, fun I' hI' ↦ by simpa using hI'⟩
  | @step H H₁ H₂ F₁ F₂ h₁ _ ih =>
    obtain ⟨hV₂₁, hF₂sub, hdisj₂, hα₂, hlift₂⟩ := ih
    obtain ⟨hdisj₁, hα₁, hlift₁⟩ := h₁.sound
    have hV₁ : H₁.verts ⊆ H.verts := h₁.verts_subset
    have hF₁sub : F₁ ⊆ H.verts := by
      obtain ⟨I₁, hI₁, -⟩ := exists_isMaximumStrongIndepSet H₁
      exact Finset.subset_union_right.trans (hlift₁ I₁ hI₁).isStrongIndepSet.subset_verts
    have hdisjF : Disjoint F₂ F₁ := (hdisj₁.mono_right hF₂sub).symm
    refine ⟨hV₂₁.trans hV₁, Finset.union_subset (hF₂sub.trans hV₁) hF₁sub,
      Finset.disjoint_union_left.mpr ⟨hdisj₂, hdisj₁.mono_right hV₂₁⟩, ?_, fun I' hI' ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hdisjF, hα₁, hα₂]
      omega
    · rw [← Finset.union_assoc]
      exact hlift₁ (I' ∪ F₂) (hlift₂ I' hI')

/-- **Termination of the Iterative Reduction Framework (`main.tex:788-789`)**: every finite
hypergraph `H` reduces in finitely many steps to an irreducible kernel `H'` admitting no further
reduction step, with exact independence-number offset `#F` and MIS lifting. -/
theorem ReductionSeq.exists_irreducible [DecidableEq V] (H : MultiHypergraph V E) :
    ∃ (H' : MultiHypergraph V E) (F : Finset V),
      ReductionSeq H H' F ∧ ∀ (H'' : MultiHypergraph V E) (F' : Finset V),
        ¬ ReductionStep H' H'' F' := by
  suffices h : ∀ n : ℕ, ∀ H : MultiHypergraph V E, #H.verts + #H.edges = n →
      ∃ (H' : MultiHypergraph V E) (F : Finset V),
        ReductionSeq H H' F ∧ ∀ (H'' : MultiHypergraph V E) (F' : Finset V),
          ¬ ReductionStep H' H'' F' from
    h (#H.verts + #H.edges) H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hmeas
    by_cases hred : ∃ H₁ F₁, ReductionStep H H₁ F₁
    · obtain ⟨H₁, F₁, hstep⟩ := hred
      have hlt : #H₁.verts + #H₁.edges < n := hmeas ▸ hstep.measure_lt
      obtain ⟨H', F₂, hseq, hirred⟩ := ih (#H₁.verts + #H₁.edges) hlt H₁ rfl
      exact ⟨H', F₂ ∪ F₁, ReductionSeq.step hstep hseq, hirred⟩
    · push Not at hred
      exact ⟨H, ∅, ReductionSeq.refl H, hred⟩

end ReductionFramework

end Papers.arxiv_2602_10781
