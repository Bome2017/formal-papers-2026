module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import PaperLib.Combinatorics.TrianglePacking.Basic

/-!
# Perron-Weighted Counting Method (`arXiv:2609.20225`, Section 2.1)

Formalization of the spectral/structural reduction helpers and the Perron-weighted triangle and
outside-edge counting framework from Section 2.1 of Yongtao Li, Lele Liu, and Bo Ning,
*The spectral Erdős book theorem: sharp bounds and stability* (`arXiv:2609.20225`).

## Main declarations

- **Spectral and structural helpers**:
  - `SimpleGraph.SpectralBook.exists_connectedComponent_adjSpectralRadius_eq`
  - `SimpleGraph.SpectralBook.degree_induce_posDegree_pos`
  - `SimpleGraph.SpectralBook.adjSpectralRadius_induce_posDegree_eq`
  - `SimpleGraph.SpectralBook.card_edgeFinset_induce_posDegree_eq`
  - `SimpleGraph.SpectralBook.bookSize_induce_posDegree_eq`
  - `SimpleGraph.SpectralBook.card_cliqueFinset_three_induce_posDegree_eq`
  - `SimpleGraph.SpectralBook.two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius`
  - `SimpleGraph.SpectralBook.two_mul_card_edgeFinset_eq_card_mul_adjSpectralRadius_iff_isRegular`
  - `SimpleGraph.SpectralBook.adjSpectralRadius_turanGraph_two`
  - `SimpleGraph.SpectralBook.adjSpectralRadius_turanGraph_two_sq`
  - `SimpleGraph.SpectralBook.adjSpectralRadius_turanGraph_two_le_half`
  - `SimpleGraph.SpectralBook.Connected.exists_pos_l1Unit_eigenvector`
- **Perron-weighted statistics (`t_{uv}`, `t_v`, `s_v`, `T`, `S`)**:
  - `SimpleGraph.SpectralBook.edgeTriangleCount`, `_def`, `_comm`, `_le_bookSize`
  - `SimpleGraph.SpectralBook.vertexTriangleCount`, `_def`,
    `SimpleGraph.SpectralBook.two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount`,
    `SimpleGraph.SpectralBook.vertexTriangleCount_eq_card_triangles_containing`,
    `SimpleGraph.SpectralBook.sum_vertexTriangleCount_eq_three_mul_card_cliqueFinset_three`
  - `SimpleGraph.SpectralBook.outsideEdgeCount`, `_def`,
    `SimpleGraph.SpectralBook.outsideEdgeCount_eq_card_edgeFinset_induce_not_adj`,
    `SimpleGraph.SpectralBook.outsideEdgeCount_eq_zero_iff`
  - `SimpleGraph.SpectralBook.weightedTriangles`, `_def`, `_nonneg`,
    `SimpleGraph.SpectralBook.weightedTriangles_eq_sum_cliqueFinset_three`
  - `SimpleGraph.SpectralBook.weightedOutsideEdges`, `_def`, `_nonneg`
- **Three basic relations and spectral Bollobás–Nikiforov inequality**:
  - `SimpleGraph.SpectralBook.sum_neighborFinset_degree_eq`,
    `SimpleGraph.SpectralBook.sum_neighborFinset_degree_eq_real`,
    `SimpleGraph.SpectralBook.weightedTriangles_sub_weightedOutsideEdges`
  - `SimpleGraph.SpectralBook.sum_neighborFinset_vertexTriangleCount_le`,
    `SimpleGraph.SpectralBook.sum_neighborFinset_vertexTriangleCount_eq_iff`,
    `SimpleGraph.SpectralBook.adjSpectralRadius_mul_weightedTriangles_le`,
    `SimpleGraph.SpectralBook.adjSpectralRadius_mul_weightedTriangles_eq_iff`
  - `SimpleGraph.SpectralBook.weightedTriangles_le_half_bookSize_mul_adjSpectralRadius`,
    `SimpleGraph.SpectralBook.weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff`
  - `SimpleGraph.SpectralBook.weightedTriangles_pos_of_card_edgeFinset_le_sq`,
    `SimpleGraph.SpectralBook.not_cliqueFree_three_of_weightedTriangles_pos`,
    `SimpleGraph.SpectralBook.one_le_bookSize_of_not_cliqueFree_three`,
    `SimpleGraph.SpectralBook.not_cliqueFree_three_of_card_edgeFinset_le_sq`,
    `SimpleGraph.SpectralBook.one_le_bookSize_of_card_edgeFinset_le_sq`
  - `SimpleGraph.SpectralBook.spectral_bollobas_nikiforov`

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- Section 2, Subsection 2.1:
  - `\label{lem:degree-neighborhood}`, `\label{eq:TS}`:
    `sum_neighborFinset_degree_eq`, `sum_neighborFinset_degree_eq_real`,
    `weightedTriangles_sub_weightedOutsideEdges`.
  - `\label{lem:charging}`, `\label{eq:rhoT}`:
    `sum_neighborFinset_vertexTriangleCount_le`, `sum_neighborFinset_vertexTriangleCount_eq_iff`,
    `adjSpectralRadius_mul_weightedTriangles_le`, `adjSpectralRadius_mul_weightedTriangles_eq_iff`.
  - `\label{lem:T-upper}`, `\label{eq:T-upper}`:
    `weightedTriangles_le_half_bookSize_mul_adjSpectralRadius`,
    `weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff`.
  - `\label{lem:triangle}`:
    `weightedTriangles_pos_of_card_edgeFinset_le_sq`,
    `not_cliqueFree_three_of_weightedTriangles_pos`,
    `one_le_bookSize_of_not_cliqueFree_three`,
    `not_cliqueFree_three_of_card_edgeFinset_le_sq`,
    `one_le_bookSize_of_card_edgeFinset_le_sq`.
  - `\label{eq:spectral-BN}`: `spectral_bollobas_nikiforov`.
  - `\label{eq:sv-open-closed}`: `outsideEdgeCount_eq_card_edgeFinset_induce_not_adj`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph.SpectralBook

/-! ### 1. Spectral and Structural Helpers -/

section SpectralStructuralHelpers

private lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    #(G.induce S).edgeFinset ≤ #G.edgeFinset := by
  classical
  rw [edgeFinset_card, edgeFinset_card]
  exact Fintype.card_le_of_embedding (Embedding.induce S).mapEdgeSet

private lemma bookSize_induce_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S]
    [DecidableRel (G.induce S).Adj] :
    (G.induce S).bookSize ≤ G.bookSize := by
  rw [bookSize_def]
  refine Finset.sup_le fun p hp ↦ ?_
  have hadj : G.Adj p.1.1 p.2.1 := (mem_filter.mp hp).2
  have hcard :
      #((G.induce S).neighborFinset p.1 ∩ (G.induce S).neighborFinset p.2) ≤
        #(G.neighborFinset p.1.1 ∩ G.neighborFinset p.2.1) := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw ⊢
    exact hw
  exact hcard.trans (card_inter_neighborFinset_le_bookSize hadj)

private lemma card_cliqueFinset_three_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S]
    [DecidableRel (G.induce S).Adj] :
    #((G.induce S).cliqueFinset 3) ≤ #(G.cliqueFinset 3) := by
  refine Finset.card_le_card_of_injOn (fun K ↦ K.map (.subtype (· ∈ S)))
    (fun K hK ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_injective (.subtype (· ∈ S)) h)
  rw [mem_coe, mem_cliqueFinset_iff] at hK ⊢
  exact (isNClique_induce_iff S K 3).mp hK

/-- For any nonempty finite simple graph `G`, there exists a connected component `c` whose
induced subgraph `(G.induce c.supp)` is connected, has the same adjacency spectral radius as `G`,
and has at most as many edges, book size, and triangles as `G`. -/
theorem exists_connectedComponent_adjSpectralRadius_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : G.ConnectedComponent,
      (G.induce c.supp).Connected ∧
      (G.induce c.supp).adjSpectralRadius = G.adjSpectralRadius ∧
      #(G.induce c.supp).edgeFinset ≤ #G.edgeFinset ∧
      (G.induce c.supp).bookSize ≤ G.bookSize ∧
      #((G.induce c.supp).cliqueFinset 3) ≤ #(G.cliqueFinset 3) := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
  let c : G.ConnectedComponent := G.connectedComponentMk u₀
  have hconn : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  let w : c.supp → ℝ := fun u ↦ v u.1
  have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ hv_nn u.1
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨⟨u₀, rfl⟩, hu₀⟩
  have hwe : (G.induce c.supp).adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    ext u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hbij : ∑ y ∈ (G.induce c.supp).neighborFinset u, w y =
        ∑ y ∈ G.neighborFinset u.1, v y := by
      refine Finset.sum_nbij Subtype.val
        (fun y hy ↦ by simpa [mem_neighborFinset] using hy)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
        (fun _ _ ↦ rfl)
      rw [mem_coe, mem_neighborFinset] at hy
      have hyc : y ∈ c.supp := c.mem_supp_of_adj_mem_supp u.2 hy
      exact ⟨⟨y, hyc⟩, mem_coe.mpr ((mem_neighborFinset _ _ _).mpr hy), rfl⟩
    rw [hbij, ← adjMatrix_mulVec_apply, heig, Pi.smul_apply, smul_eq_mul]
  have hspec : (G.induce c.supp).adjSpectralRadius = G.adjSpectralRadius :=
    (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne hwe).symm
  exact ⟨c, hconn, hspec, card_edgeFinset_induce_le G c.supp, bookSize_induce_le G c.supp,
    card_cliqueFinset_three_induce_le G c.supp⟩

private lemma neighborSet_subset_posDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.neighborSet v ⊆ {w : V | 0 < G.degree w} := by
  intro w hw
  rw [mem_neighborSet] at hw
  exact (G.degree_pos_iff_exists_adj w).mpr ⟨v, hw.symm⟩

private lemma support_subset_posDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.support ⊆ {v : V | 0 < G.degree v} := by
  intro v hv
  exact (G.degree_pos_iff_exists_adj v).mpr (G.mem_support.mp hv)

/-- Every vertex in the induced subgraph of `G` on `{v : V | 0 < G.degree v}` has strictly
positive degree. -/
theorem degree_induce_posDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : {v : V | 0 < G.degree v}) :
    0 < (G.induce {v : V | 0 < G.degree v}).degree v := by
  rw [G.degree_induce_of_neighborSet_subset (neighborSet_subset_posDegree G v.1)]
  exact v.2

/-- Restricting a finite simple graph `G` to `{v : V | 0 < G.degree v}` preserves the number of
edges. -/
theorem card_edgeFinset_induce_posDegree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.induce {v : V | 0 < G.degree v}).edgeFinset = #G.edgeFinset :=
  G.card_edgeFinset_induce_of_support_subset (support_subset_posDegree G)

/-- Restricting a finite simple graph `G` to `{v : V | 0 < G.degree v}` preserves the adjacency
spectral radius. -/
theorem adjSpectralRadius_induce_posDegree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.induce {v : V | 0 < G.degree v}).adjSpectralRadius = G.adjSpectralRadius := by
  classical
  let S : Set V := {v : V | 0 < G.degree v}
  refine le_antisymm (G.adjSpectralRadius_induce_le S) ?_
  rcases isEmpty_or_nonempty S with hS | hS
  · have hbot : G = ⊥ := by
      ext u w
      simp only [bot_adj, iff_false]
      intro hadj
      exact hS.false ⟨u, (G.degree_pos_iff_exists_adj u).mpr ⟨w, hadj⟩⟩
    have hmat : G.adjMatrix ℝ = 0 := by
      ext i j
      simp [adjMatrix_apply, hbot]
    rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
    exact adjSpectralRadius_nonneg _
  · obtain ⟨u₀, _⟩ := hS
    have : Nonempty V := ⟨u₀⟩
    rcases eq_or_lt_of_le G.adjSpectralRadius_nonneg with h0 | hρ_pos
    · rw [← h0]
      exact adjSpectralRadius_nonneg _
    · obtain ⟨x, -, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hx_zero : ∀ v : V, v ∉ S → x v = 0 := by
        intro v hv
        have hv0 : G.degree v = 0 := Nat.eq_zero_of_not_pos hv
        have hnbr : G.neighborFinset v = ∅ :=
          Finset.card_eq_zero.mp (G.card_neighborFinset_eq_degree v ▸ hv0)
        have hrow := congrFun heig v
        rw [adjMatrix_mulVec_apply, hnbr, Finset.sum_empty, Pi.smul_apply, smul_eq_mul] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_left hρ_pos.ne'
      let y : S → ℝ := fun u ↦ x u.1
      have hy_dot : y ⬝ᵥ y = 1 := by
        have hsub : ∑ u : S, x u.1 * x u.1 = ∑ v : V, x v * x v := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ S)
            (fun v ↦ x v * x v)]
          have hzero : ∑ v ∈ Finset.univ.filter (· ∉ S), x v * x v = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by
              rw [hx_zero v (Finset.mem_filter.mp hv).2, mul_zero]
          have hSsum : ∑ u : S, x u.1 * x u.1 = ∑ v ∈ Finset.univ.filter (· ∈ S), x v * x v := by
            rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ S)) (fun v ↦ x v * x v)]
            refine Finset.sum_bij
              (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦
                Subtype.ext (congrArg (Subtype.val : ↥(Finset.univ.filter (· ∈ S)) → V) h))
              (fun v _ ↦ ⟨⟨v.1, (Finset.mem_filter.mp v.2).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hSsum, hzero, add_zero]
        simpa [dotProduct, y] using hsub.trans hx1
      have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_dot
      have hy_eig : (G.induce S).adjMatrix ℝ *ᵥ y = G.adjSpectralRadius • y := by
        ext u
        rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
        have hsum : ∑ w ∈ (G.induce S).neighborFinset u, y w =
            ∑ w ∈ G.neighborFinset u.1, x w := by
          refine Finset.sum_nbij Subtype.val
            (fun w hw ↦ by simpa [mem_neighborFinset] using hw)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun w hw ↦ ?_)
            (fun _ _ ↦ rfl)
          rw [mem_coe, mem_neighborFinset] at hw
          exact ⟨⟨w, neighborSet_subset_posDegree G u.1 hw⟩,
            mem_coe.mpr ((mem_neighborFinset _ _ _).mpr hw), rfl⟩
        rw [hsum, ← adjMatrix_mulVec_apply, heig, Pi.smul_apply, smul_eq_mul]
      refine (G.induce S).le_adjSpectralRadius_of_dotProduct_mulVec hy_ne ?_
      rw [hy_eig, dotProduct_smul, smul_eq_mul, hy_dot, mul_one]

/-- Restricting a finite simple graph `G` to `{v : V | 0 < G.degree v}` preserves `G.bookSize`. -/
theorem bookSize_induce_posDegree_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.induce {v : V | 0 < G.degree v}).bookSize = G.bookSize := by
  let S : Set V := {v : V | 0 < G.degree v}
  refine le_antisymm (bookSize_induce_le G S) ?_
  rw [bookSize_def]
  refine Finset.sup_le fun p hp ↦ ?_
  have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
  have hp1 : p.1 ∈ S := (G.degree_pos_iff_exists_adj p.1).mpr ⟨p.2, hadj⟩
  have hp2 : p.2 ∈ S := (G.degree_pos_iff_exists_adj p.2).mpr ⟨p.1, hadj.symm⟩
  have hcard :
      #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) ≤
        #((G.induce S).neighborFinset ⟨p.1, hp1⟩ ∩ (G.induce S).neighborFinset ⟨p.2, hp2⟩) := by
    refine Finset.card_le_card_of_injOn
      (fun w ↦ if hw : w ∈ S then ⟨w, hw⟩ else ⟨p.1, hp1⟩)
      (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
    · rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      have hwS : w ∈ S := (G.degree_pos_iff_exists_adj w).mpr ⟨p.1, hw.1.symm⟩
      simp only [hwS, ↓reduceDIte, mem_coe, mem_inter, mem_neighborFinset, induce_adj]
      exact hw
    · rw [mem_coe, mem_inter, mem_neighborFinset, mem_neighborFinset] at hw₁ hw₂
      have hw₁S : w₁ ∈ S := (G.degree_pos_iff_exists_adj w₁).mpr ⟨p.1, hw₁.1.symm⟩
      have hw₂S : w₂ ∈ S := (G.degree_pos_iff_exists_adj w₂).mpr ⟨p.1, hw₂.1.symm⟩
      simp only [hw₁S, hw₂S, ↓reduceDIte] at h
      exact congrArg Subtype.val h
  exact hcard.trans (card_inter_neighborFinset_le_bookSize hadj)

private lemma cliqueFinset_three_subset_posDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} (hK : G.IsNClique 3 K) :
    ∀ x ∈ K, x ∈ {v : V | 0 < G.degree v} := by
  classical
  intro x hx
  obtain ⟨a, b, _, hTer⟩ := Finset.card_eq_two.mp (hK.erase_of_mem hx).card_eq
  have ha : a ∈ K.erase x := hTer.symm ▸ (by simp : a ∈ ({a, b} : Finset V))
  exact (G.degree_pos_iff_exists_adj x).mpr
    ⟨a, hK.isClique hx (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm⟩

/-- Restricting a finite simple graph `G` to `{v : V | 0 < G.degree v}` preserves the number of
triangles `G.cliqueFinset 3`. -/
theorem card_cliqueFinset_three_induce_posDegree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #((G.induce {v : V | 0 < G.degree v}).cliqueFinset 3) = #(G.cliqueFinset 3) := by
  let S : Set V := {v : V | 0 < G.degree v}
  refine le_antisymm (card_cliqueFinset_three_induce_le G S) ?_
  refine Finset.card_le_card_of_injOn
    (fun K ↦ K.subtype (· ∈ S))
    (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ h ↦ ?_)
  · rw [mem_coe, mem_cliqueFinset_iff] at hK ⊢
    have hmap : (K.subtype (· ∈ S)).map (.subtype (· ∈ S)) = K := by
      rw [Finset.subtype_map, Finset.filter_eq_self.mpr (cliqueFinset_three_subset_posDegree hK)]
    rw [isNClique_induce_iff S (K.subtype (· ∈ S)) 3, hmap]
    exact hK
  · rw [mem_coe, mem_cliqueFinset_iff] at hK₁ hK₂
    have hmap₁ : (K₁.subtype (· ∈ S)).map (.subtype (· ∈ S)) = K₁ := by
      rw [Finset.subtype_map, Finset.filter_eq_self.mpr (cliqueFinset_three_subset_posDegree hK₁)]
    have hmap₂ : (K₂.subtype (· ∈ S)).map (.subtype (· ∈ S)) = K₂ := by
      rw [Finset.subtype_map, Finset.filter_eq_self.mpr (cliqueFinset_three_subset_posDegree hK₂)]
    have hmap := congrArg (Finset.map (.subtype (· ∈ S))) h
    rwa [hmap₁, hmap₂] at hmap

/-- Average-degree lower bound on the spectral radius:
`2 * #G.edgeFinset ≤ Fintype.card V * G.adjSpectralRadius`. -/
theorem two_mul_card_edgeFinset_le_card_mul_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) * G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Finset.eq_empty_of_isEmpty G.edgeFinset]
  · have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    let c : V → ℝ := 1
    have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
    have hcAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 2 * (#G.edgeFinset : ℝ) := by
      rw [← hsum]
      simp [c, dotProduct, adjMatrix_mulVec_apply]
    have hle := G.adjSpectralRadius_dotProduct_mulVec_le c
    rw [hcc, hcAc, mul_comm G.adjSpectralRadius] at hle
    exact hle

/-- On a nonempty finite vertex set, `2 * #G.edgeFinset = Fintype.card V * G.adjSpectralRadius`
if and only if `G` is regular. -/
theorem two_mul_card_edgeFinset_eq_card_mul_adjSpectralRadius_iff_isRegular {V : Type*}
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * G.adjSpectralRadius ↔ G.IsRegular := by
  constructor
  · intro heq
    let c : V → ℝ := 1
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
    have hcAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 2 * (#G.edgeFinset : ℝ) := by
      rw [← hsum]
      simp [c, dotProduct, adjMatrix_mulVec_apply]
    have hatt : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) =
        (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (c ⬝ᵥ c) := by
      rw [← G.adjSpectralRadius_eq_maxEigenvalue, hcc, hcAc, heq, mul_comm]
    have heig := (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hatt
    rw [← G.adjSpectralRadius_eq_maxEigenvalue] at heig
    have hdeg : ∀ v : V, (G.degree v : ℝ) = G.adjSpectralRadius := fun v ↦ by
      have hv := congrFun heig v
      simpa [c, adjMatrix_mulVec_apply] using hv
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ ?_⟩
    exact_mod_cast (hdeg v).trans (hdeg v₀).symm
  · rintro ⟨d, hd⟩
    have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by
      rw [Finset.sum_congr rfl fun v _ ↦ hd v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2m : 2 * #G.edgeFinset = Fintype.card V * d :=
      G.sum_degrees_eq_twice_card_edges.symm.trans hsum
    rw [hd.adjSpectralRadius_eq]
    exact_mod_cast h2m

private def turanGraphTwoIsoCompleteBipartite (n : ℕ) :
    turanGraph n 2 ≃g completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2)) where
  toFun v :=
    if hv : v.1 % 2 = 0 then Sum.inl ⟨v.1 / 2, by omega⟩
    else Sum.inr ⟨v.1 / 2, by omega⟩
  invFun := Sum.elim (fun k ↦ ⟨2 * k.1, by omega⟩) (fun k ↦ ⟨2 * k.1 + 1, by omega⟩)
  left_inv v := by
    have hv_lt := v.isLt
    by_cases hv : v.1 % 2 = 0
    · simp only [hv, ↓reduceDIte, Sum.elim_inl]
      ext
      dsimp
      omega
    · simp only [hv, ↓reduceDIte, Sum.elim_inr]
      ext
      dsimp
      omega
  right_inv x := by
    cases x with
    | inl k =>
      have hk_lt := k.isLt
      simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceDIte, Sum.inl.injEq]
      ext
      dsimp
      omega
    | inr k =>
      have hk_lt := k.isLt
      have hmod : (2 * k.1 + 1) % 2 ≠ 0 := by omega
      simp only [Sum.elim_inr, hmod, ↓reduceDIte, Sum.inr.injEq]
      ext
      dsimp
      omega
  map_rel_iff' {u v} := by
    rw [turanGraph_adj]
    by_cases hu : u.1 % 2 = 0 <;> by_cases hv : v.1 % 2 = 0 <;>
      simp [hu, hv, completeBipartiteGraph_adj] <;> omega

private lemma add_one_div_two_mul_div_two (n : ℕ) :
    ((n + 1) / 2) * (n / 2) = n ^ 2 / 4 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k + k + 1) / 2 = k := by omega
    have h2 : (k + k) / 2 = k := by omega
    have h3 : (k + k) ^ 2 / 4 = k * k := by
      rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by decide)]
    rw [h1, h2, h3]
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have h3 : (2 * k + 1) ^ 2 / 4 = (k + 1) * k := by
      rw [show (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 by ring]
      omega
    rw [h1, h2, h3]

/-- The real adjacency spectral radius of the bipartite Turán graph `turanGraph n 2` equals
`√(⌊n^2 / 4⌋)`. -/
theorem adjSpectralRadius_turanGraph_two (n : ℕ) :
    (turanGraph n 2).adjSpectralRadius = Real.sqrt ((n ^ 2 / 4 : ℕ) : ℝ) := by
  classical
  rw [(turanGraphTwoIsoCompleteBipartite n).adjSpectralRadius_eq,
    adjSpectralRadius_completeBipartiteGraph_fin, ← Nat.cast_mul, add_one_div_two_mul_div_two]

/-- The squared adjacency spectral radius of `turanGraph n 2` equals `⌊n^2 / 4⌋`. -/
theorem adjSpectralRadius_turanGraph_two_sq (n : ℕ) :
    (turanGraph n 2).adjSpectralRadius ^ 2 = ((n ^ 2 / 4 : ℕ) : ℝ) := by
  rw [adjSpectralRadius_turanGraph_two, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Upper bound `(turanGraph n 2).adjSpectralRadius ≤ n / 2`. -/
theorem adjSpectralRadius_turanGraph_two_le_half (n : ℕ) :
    (turanGraph n 2).adjSpectralRadius ≤ (n : ℝ) / 2 := by
  rw [adjSpectralRadius_turanGraph_two]
  have hle : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ ((n : ℝ) / 2) ^ 2 := by
    have hnat : ((n ^ 2 / 4 : ℕ) : ℝ) * 4 ≤ (n ^ 2 : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n ^ 2) 4
    linarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- Every connected finite simple graph admits a strictly positive `L^1`-normalized Perron
eigenvector `x` (`∀ v, 0 < x v` and `∑ v, x v = 1`) for `G.adjSpectralRadius`. -/
theorem Connected.exists_pos_l1Unit_eigenvector {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ x : V → ℝ, (∀ v, 0 < x v) ∧ (∑ v, x v = 1) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_adjSpectralRadius
  let s : ℝ := ∑ i : V, v i
  have hs_pos : 0 < s := Finset.sum_pos (fun i _ ↦ hv_pos i) Finset.univ_nonempty
  refine ⟨s⁻¹ • v, fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv_pos i), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'
  · rw [Matrix.mulVec_smul, heig, smul_comm]

end SpectralStructuralHelpers

/-! ### 2. Perron-Weighted Statistics (`t_{uv}`, `t_v`, `s_v`, `T`, `S`) -/

section PerronWeightedStats

/-- The number `t_{uv} = |N(u) ∩ N(v)|` of common neighbors of `u` and `v` in `G`. -/
def edgeTriangleCount {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) : ℕ :=
  #(G.neighborFinset u ∩ G.neighborFinset v)

/-- Definitional unfolding of `edgeTriangleCount`. -/
theorem edgeTriangleCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    edgeTriangleCount G u v = #(G.neighborFinset u ∩ G.neighborFinset v) :=
  rfl

/-- Symmetry of `edgeTriangleCount` in its two vertex arguments. -/
theorem edgeTriangleCount_comm {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u v : V) :
    edgeTriangleCount G u v = edgeTriangleCount G v u := by
  rw [edgeTriangleCount_def, edgeTriangleCount_def, Finset.inter_comm]

/-- For every edge `uv` of `G`, `edgeTriangleCount G u v ≤ G.bookSize`. -/
theorem edgeTriangleCount_le_bookSize {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    edgeTriangleCount G u v ≤ G.bookSize :=
  card_inter_neighborFinset_le_bookSize huv

/-- The number `t_v = e(G[N(v)])` of edges inside the neighborhood of `v` (equivalently, the
number of triangles containing `v`). -/
def vertexTriangleCount {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v : V) : ℕ :=
  #(G.induce (G.neighborSet v)).edgeFinset

/-- Definitional unfolding of `vertexTriangleCount`. -/
theorem vertexTriangleCount_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v : V) :
    vertexTriangleCount G v = #(G.induce (G.neighborSet v)).edgeFinset :=
  rfl

/-- Twice `vertexTriangleCount G v` equals the sum of `edgeTriangleCount G u v` over neighbors
`u ∈ G.neighborFinset v`. -/
theorem two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    2 * vertexTriangleCount G v = ∑ u ∈ G.neighborFinset v, edgeTriangleCount G u v := by
  rw [vertexTriangleCount_def, ← (G.induce (G.neighborSet v)).sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : G.neighborSet v,
      (G.induce (G.neighborSet v)).degree u = edgeTriangleCount G u.1 v := fun u ↦ by
    rw [← card_neighborFinset_eq_degree, edgeTriangleCount_def]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u.1 w.1).mpr hw, (G.mem_neighborFinset v w.1).mpr w.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact ⟨⟨w, hw.2⟩, (mem_neighborFinset (G.induce (G.neighborSet v)) u
        ⟨w, hw.2⟩).mpr hw.1, rfl⟩
  simp_rw [hdeg]
  refine Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ (G.mem_neighborFinset v u.1).mpr u.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (G.mem_neighborFinset v u).mp hu⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- `vertexTriangleCount G v` equals the number of triangles (`3`-cliques) of `G` containing `v`.
-/
theorem vertexTriangleCount_eq_card_triangles_containing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    vertexTriangleCount G v = #((G.cliqueFinset 3).filter (v ∈ ·)) := by
  rw [vertexTriangleCount_def, ← G.vertexCliqueCount_three_eq_card_edgeFinset_induce v,
    vertexCliqueCount_def]

/-- Summing `vertexTriangleCount G v` over all vertices counts every triangle three times. -/
theorem sum_vertexTriangleCount_eq_three_mul_card_cliqueFinset_three {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, vertexTriangleCount G v = 3 * #(G.cliqueFinset 3) := by
  simp_rw [vertexTriangleCount_eq_card_triangles_containing, ← vertexCliqueCount_def]
  exact G.sum_vertexCliqueCount_eq_mul_card_cliqueFinset 3

/-- The number `s_v = e(G[V \ N[v]])` of edges having both endpoints outside the closed
neighborhood `N[v]`. -/
def outsideEdgeCount {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) : ℕ :=
  #(G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}).edgeFinset

/-- Definitional unfolding of `outsideEdgeCount`. -/
theorem outsideEdgeCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    outsideEdgeCount G v = #(G.induce {w : V | w ≠ v ∧ ¬ G.Adj v w}).edgeFinset :=
  rfl

/-- `outsideEdgeCount G v` coincides with the number of edges in `G[V \ N(v)]` (since no edge
incident with `v` has its other endpoint outside `N(v)`). -/
theorem outsideEdgeCount_eq_card_edgeFinset_induce_not_adj {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    outsideEdgeCount G v = #(G.induce {w : V | ¬ G.Adj v w}).edgeFinset := by
  rw [outsideEdgeCount_def]
  let f : {w : V | w ≠ v ∧ ¬ G.Adj v w} → {w : V | ¬ G.Adj v w} := fun u ↦ ⟨u.1, u.2.2⟩
  refine Finset.card_bij (fun e _ ↦ e.map f) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with | _ a b => exact he
  · intro e₁ _ e₂ _ heq
    have hinj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : {w : V | ¬ G.Adj v w} → V) h)
    exact Sym2.map.injective hinj heq
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a.1 b.1 := he
      have ha_ne : a.1 ≠ v := fun h ↦ b.2 (by rw [h] at hadj; exact hadj)
      have hb_ne : b.1 ≠ v := fun h ↦ a.2 (by rw [h] at hadj; exact hadj.symm)
      refine ⟨s(⟨a.1, ha_ne, a.2⟩, ⟨b.1, hb_ne, b.2⟩), mem_edgeFinset.mpr hadj, rfl⟩

/-- `outsideEdgeCount G v = 0` holds if and only if every edge of `G` meets `N(v)`. -/
theorem outsideEdgeCount_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    outsideEdgeCount G v = 0 ↔ ∀ a b : V, G.Adj a b → G.Adj v a ∨ G.Adj v b := by
  rw [outsideEdgeCount_eq_card_edgeFinset_induce_not_adj, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h a b hab
    by_contra! hnot
    exact h s(⟨a, hnot.1⟩, ⟨b, hnot.2⟩) (mem_edgeFinset.mpr hab)
  · intro h e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj]
      intro hab
      exact (h a.1 b.1 hab).elim a.2 b.2

/-- The Perron-weighted triangle count `T = ∑ v, x v * t_v`. -/
def weightedTriangles {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  ∑ v : V, x v * (vertexTriangleCount G v : ℝ)

/-- Definitional unfolding of `weightedTriangles`. -/
theorem weightedTriangles_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    weightedTriangles G x = ∑ v : V, x v * (vertexTriangleCount G v : ℝ) :=
  rfl

/-- Nonnegativity of `weightedTriangles G x` when `x` is entrywise nonnegative. -/
theorem weightedTriangles_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ weightedTriangles G x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hx v) (Nat.cast_nonneg _)

/-- Rewriting `weightedTriangles G x` as a sum over triangles:
`T = ∑ K ∈ G.cliqueFinset 3, ∑ v ∈ K, x v`. -/
theorem weightedTriangles_eq_sum_cliqueFinset_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    weightedTriangles G x = ∑ K ∈ G.cliqueFinset 3, ∑ v ∈ K, x v := by
  rw [weightedTriangles_def]
  have hterm : ∀ v : V, x v * (vertexTriangleCount G v : ℝ) =
      ∑ K ∈ G.cliqueFinset 3, if v ∈ K then x v else 0 := fun v ↦ by
    rw [vertexTriangleCount_eq_card_triangles_containing, Finset.card_filter, Nat.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- The Perron-weighted outside-edge count `S = ∑ v, x v * s_v`. -/
def weightedOutsideEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) : ℝ :=
  ∑ v : V, x v * (outsideEdgeCount G v : ℝ)

/-- Definitional unfolding of `weightedOutsideEdges`. -/
theorem weightedOutsideEdges_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    weightedOutsideEdges G x = ∑ v : V, x v * (outsideEdgeCount G v : ℝ) :=
  rfl

/-- Nonnegativity of `weightedOutsideEdges G x` when `x` is entrywise nonnegative. -/
theorem weightedOutsideEdges_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ weightedOutsideEdges G x :=
  Finset.sum_nonneg fun v _ ↦ mul_nonneg (hx v) (Nat.cast_nonneg _)

end PerronWeightedStats

/-! ### 3. Three Basic Relations and Spectral Bollobás–Nikiforov Inequality -/

section ThreeBasicRelations

private lemma card_edgeFinset_induce_eq_of_eq {V : Type*} {G : SimpleGraph V}
    {s t : Set V} [h1 : Fintype (G.induce s).edgeSet] [h2 : Fintype (G.induce t).edgeSet]
    (h : s = t) : #(G.induce s).edgeFinset = #(G.induce t).edgeFinset := by
  subst h
  rw [Subsingleton.elim h1 h2]

private lemma card_edgeFinset_induce_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #(G.induce (S : Set V)).edgeFinset = #{e ∈ G.edgeFinset | e.toFinset ⊆ S} :=
  (G.card_filter_edgeFinset_toFinset_subset S).symm

private lemma sum_mul_sum_neighborFinset_eig {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (f : V → ℝ) :
    ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, f u =
      G.adjSpectralRadius * ∑ u : V, x u * f u := by
  have hrow : ∀ u : V, ∑ v ∈ G.neighborFinset u, x v = G.adjSpectralRadius * x u := fun u ↦ by
    have hu := congrFun hx_eig u
    simpa [adjMatrix_mulVec_apply] using hu
  calc ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, f u
      = ∑ v : V, ∑ u ∈ G.neighborFinset v, f u * x v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, f u * x v := by
        simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [G.adj_comm]
    _ = ∑ u : V, f u * ∑ v ∈ G.neighborFinset u, x v :=
        Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ u : V, f u * (G.adjSpectralRadius * x u) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hrow u]
    _ = G.adjSpectralRadius * ∑ u : V, x u * f u := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_mul_degree_eq_adjSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    ∑ v : V, x v * (G.degree v : ℝ) = G.adjSpectralRadius := by
  have hdeg : ∀ v : V, (G.degree v : ℝ) = ∑ _u ∈ G.neighborFinset v, (1 : ℝ) := fun v ↦ by
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  simp_rw [hdeg]
  rw [sum_mul_sum_neighborFinset_eig G hx_eig (fun _ ↦ 1)]
  simp [hx_sum]

/-- Degree-neighborhood identity in `ℤ`: for every vertex `v`,
`∑ u ∈ N(v), d(u) = m + t_v - s_v`. -/
theorem sum_neighborFinset_degree_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) =
      (#G.edgeFinset : ℤ) + (vertexTriangleCount G v : ℤ) - (outsideEdgeCount G v : ℤ) := by
  let S₁ : Finset V := G.neighborFinset v
  let S₂ : Finset V := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have ht : (vertexTriangleCount G v : ℤ) =
      (#(G.edgeFinset.filter (·.toFinset ⊆ S₁)) : ℤ) := by
    rw [vertexTriangleCount_def, card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm]
    exact_mod_cast card_edgeFinset_induce_eq_filter G S₁
  have hs : (outsideEdgeCount G v : ℤ) =
      (#(G.edgeFinset.filter (·.toFinset ⊆ S₂)) : ℤ) := by
    have hset : {w : V | w ≠ v ∧ ¬ G.Adj v w} = (S₂ : Set V) := by
      ext w
      simp [S₂, and_comm]
    rw [outsideEdgeCount_def, card_edgeFinset_induce_eq_of_eq hset]
    exact_mod_cast card_edgeFinset_induce_eq_filter G S₂
  have hlhs : ∑ u ∈ G.neighborFinset v, (G.degree u : ℤ) =
      ∑ d : G.Dart, if d.fst ∈ G.neighborFinset v then (1 : ℤ) else 0 := by
    have hdeg : ∀ u : V, (G.degree u : ℤ) = ∑ _w ∈ G.neighborFinset u, (1 : ℤ) := fun u ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
    simp_rw [hdeg]
    calc ∑ u ∈ G.neighborFinset v, ∑ _w ∈ G.neighborFinset u, (1 : ℤ)
        = ∑ u : V, if u ∈ G.neighborFinset v then ∑ _w ∈ G.neighborFinset u, (1 : ℤ) else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ u : V, ∑ _w ∈ G.neighborFinset u,
            if u ∈ G.neighborFinset v then (1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs <;> simp
      _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ G.Adj p.1 p.2),
            if p.1 ∈ G.neighborFinset v then (1 : ℤ) else 0 := by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [G.neighborFinset_eq_filter, Finset.sum_filter]
      _ = ∑ d : G.Dart, if d.fst ∈ G.neighborFinset v then (1 : ℤ) else 0 := by
          refine (Finset.sum_bij' (fun d _ ↦ (d.fst, d.snd))
            (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
            (fun d _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, d.adj⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
    (g := Dart.edge) (fun d _ ↦ mem_edgeFinset.mpr d.edge_mem)]
  rw [ht, hs]
  have hrhs : (#G.edgeFinset : ℤ) + (#(G.edgeFinset.filter (·.toFinset ⊆ S₁)) : ℤ) -
      (#(G.edgeFinset.filter (·.toFinset ⊆ S₂)) : ℤ) =
      ∑ e ∈ G.edgeFinset, (1 + (if e.toFinset ⊆ S₁ then (1 : ℤ) else 0) -
        (if e.toFinset ⊆ S₂ then (1 : ℤ) else 0)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.sum_boole]
  rw [hrhs]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    let d : G.Dart := ⟨(a, b), mem_edgeFinset.mp he⟩
    have hfib : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(a, b)) = {d, d.symm} := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact G.dart_edge_eq_iff d' d
    rw [hfib, Finset.sum_pair d.symm_ne.symm]
    have hadj : G.Adj a b := mem_edgeFinset.mp he
    have ha_S₁ : a ∈ S₁ ↔ G.Adj v a := G.mem_neighborFinset v a
    have hb_S₁ : b ∈ S₁ ↔ G.Adj v b := G.mem_neighborFinset v b
    have hsub₁ : s(a, b).toFinset ⊆ S₁ ↔ G.Adj v a ∧ G.Adj v b := by
      simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, ha_S₁, hb_S₁]
    have hsub₂ : s(a, b).toFinset ⊆ S₂ ↔ ¬ G.Adj v a ∧ ¬ G.Adj v b := by
      simp only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        S₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.2, hb.2⟩, fun ⟨hna, hnb⟩ ↦ ?_⟩
      have hav : a ≠ v := fun h ↦ hnb (h ▸ hadj)
      have hbv : b ≠ v := fun h ↦ hna (h ▸ hadj.symm)
      exact ⟨⟨hav, hna⟩, ⟨hbv, hnb⟩⟩
    change (if a ∈ S₁ then (1 : ℤ) else 0) + (if b ∈ S₁ then 1 else 0) = _
    simp only [ha_S₁, hb_S₁, hsub₁, hsub₂]
    by_cases ha : G.Adj v a <;> by_cases hb : G.Adj v b <;> simp [ha, hb]

/-- Degree-neighborhood identity in `ℝ`: for every vertex `v`,
`∑ u ∈ N(v), d(u) = m + t_v - s_v`. -/
theorem sum_neighborFinset_degree_eq_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      (#G.edgeFinset : ℝ) + (vertexTriangleCount G v : ℝ) - (outsideEdgeCount G v : ℝ) := by
  exact_mod_cast sum_neighborFinset_degree_eq G v

/-- First basic relation: `T - S = λ^2 - m` for any `L^1`-normalized eigenvector `x` of
`G.adjMatrix ℝ` with eigenvalue `G.adjSpectralRadius`. -/
theorem weightedTriangles_sub_weightedOutsideEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    weightedTriangles G x - weightedOutsideEdges G x =
      G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ) := by
  have hdx := sum_mul_degree_eq_adjSpectralRadius G hx_sum hx_eig
  have hlhs : ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      G.adjSpectralRadius ^ 2 := by
    rw [sum_mul_sum_neighborFinset_eig G hx_eig (fun u ↦ (G.degree u : ℝ)), hdx, sq]
  have hrhs : ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, (G.degree u : ℝ) =
      (#G.edgeFinset : ℝ) + weightedTriangles G x - weightedOutsideEdges G x := by
    simp_rw [sum_neighborFinset_degree_eq_real]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hx_sum, one_mul, weightedTriangles_def, weightedOutsideEdges_def]
  linarith

private def sym2EdgeTriangleCount {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℕ :=
  Sym2.lift ⟨edgeTriangleCount G, fun u v ↦ edgeTriangleCount_comm G u v⟩

private lemma sym2EdgeTriangleCount_eq_card_pairCliqueFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    sym2EdgeTriangleCount G e = #((G.cliqueFinset 3).filter (e.toFinset ⊆ ·)) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    have h1 : sym2EdgeTriangleCount G s(u, v) = #(G.pairCliqueFinset 3 u v) := by
      simp only [sym2EdgeTriangleCount, Sym2.lift_mk]
      have hcard := G.card_pairCliqueFinset_eq_card_cliqueFinset_induce huv 1
      have h1 : #((G.induce (G.neighborSet u ∩ G.neighborSet v)).cliqueFinset 1) =
          Fintype.card (G.neighborSet u ∩ G.neighborSet v : Set V) := by
        rw [← Finset.card_univ]
        refine (Finset.card_nbij (fun x ↦ ({x} : Finset _))
          (fun _ _ ↦ mem_coe.mpr (mem_cliqueFinset_iff.mpr (isNClique_singleton.mpr rfl)))
          (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun C hC ↦ ?_)).symm
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (mem_cliqueFinset_iff.mp (mem_coe.mp hC)).card_eq
        exact ⟨x, mem_coe.mpr (mem_univ x), rfl⟩
      rw [hcard, h1, ← Set.toFinset_card, edgeTriangleCount_def]
      congr 1
      ext w
      simp [mem_neighborFinset]
    rw [h1, pairCliqueFinset_def]
    congr 1
    ext K
    simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff]

private lemma sum_choose_two_inter_eq_sum_sym2EdgeTriangleCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S)).choose 2 =
      ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S), sym2EdgeTriangleCount G e := by
  have hL : ∀ K ∈ G.cliqueFinset 3, (#(K ∩ S)).choose 2 =
      #((G.edgeFinset.filter (·.toFinset ⊆ S)).filter (·.toFinset ⊆ K)) := by
    intro K hK
    have hKcl := mem_cliqueFinset_iff.mp hK
    rw [← Finset.card_powersetCard 2 (K ∩ S)]
    refine (Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_).symm
    · intro e he
      rw [Finset.mem_filter, Finset.mem_filter] at he
      obtain ⟨⟨he_edge, he_S⟩, he_K⟩ := he
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_inter he_K he_S,
        Sym2.card_toFinset_of_not_isDiag e
          (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he_edge))⟩
    · intro e₁ _ e₂ _ heq
      ext x
      rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, heq]
    · intro P hP
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨hP_sub, hP_card⟩ := hP
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP_card
      have ha_inter : a ∈ K ∩ S := hP_sub (by simp)
      have hb_inter : b ∈ K ∩ S := hP_sub (by simp)
      have hadj : G.Adj a b :=
        hKcl.isClique (Finset.mem_inter.mp ha_inter).1 (Finset.mem_inter.mp hb_inter).1 hab
      refine ⟨s(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr hadj, ?_⟩, ?_⟩, Sym2.toFinset_mk_eq⟩
      · simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
          (Finset.mem_inter.mp ha_inter).2, (Finset.mem_inter.mp hb_inter).2]
      · simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff,
          (Finset.mem_inter.mp ha_inter).1, (Finset.mem_inter.mp hb_inter).1]
  calc ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S)).choose 2
      = ∑ K ∈ G.cliqueFinset 3,
          #((G.edgeFinset.filter (·.toFinset ⊆ S)).filter (·.toFinset ⊆ K)) :=
        Finset.sum_congr rfl hL
    _ = ∑ K ∈ G.cliqueFinset 3, ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S),
          if e.toFinset ⊆ K then 1 else 0 :=
        Finset.sum_congr rfl fun K _ ↦ Finset.card_filter _ _
    _ = ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S),
          ∑ K ∈ G.cliqueFinset 3, if e.toFinset ⊆ K then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S), sym2EdgeTriangleCount G e := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← Finset.card_filter,
          sym2EdgeTriangleCount_eq_card_pairCliqueFinset G (Finset.mem_filter.mp he).1]

private lemma sum_neighborFinset_vertexTriangleCount_eq_sum_cliqueFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, vertexTriangleCount G u =
      ∑ K ∈ G.cliqueFinset 3, #(K ∩ G.neighborFinset v) := by
  simp_rw [vertexTriangleCount_eq_card_triangles_containing, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext u
  simp [Finset.mem_inter, and_comm]

private lemma card_inter_neighborFinset_le_two_mul_choose {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) {K : Finset V} (hK : K ∈ G.cliqueFinset 3) :
    #(K ∩ G.neighborFinset v) ≤
        2 * (#(K ∩ G.neighborFinset v)).choose 2 +
          (#(K ∩ (Finset.univ.erase v).filter (¬ G.Adj v ·))).choose 2 ∧
      (#(K ∩ G.neighborFinset v) =
          2 * (#(K ∩ G.neighborFinset v)).choose 2 +
            (#(K ∩ (Finset.univ.erase v).filter (¬ G.Adj v ·))).choose 2 ↔
        (v ∉ K → #(K ∩ G.neighborFinset v) = 1 ∨ #(K ∩ G.neighborFinset v) = 2)) := by
  let S₁ : Finset V := G.neighborFinset v
  let S₂ : Finset V := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have hKcl := mem_cliqueFinset_iff.mp hK
  by_cases hv : v ∈ K
  · have h1 : K ∩ S₁ = K.erase v := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_erase, S₁, mem_neighborFinset]
      refine ⟨fun ⟨hwK, hvw⟩ ↦ ⟨hvw.ne', hwK⟩, fun ⟨hwv, hwK⟩ ↦
        ⟨hwK, hKcl.isClique hv hwK hwv.symm⟩⟩
    have h2 : K ∩ S₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase] at hw
      exact hw.2.2 (hKcl.isClique hv hw.1 hw.2.1.1.symm)
    have hc1 : #(K ∩ S₁) = 2 := by
      rw [h1, Finset.card_erase_of_mem hv, hKcl.card_eq]
    have hc2 : #(K ∩ S₂) = 0 := by rw [h2, Finset.card_empty]
    change #(K ∩ S₁) ≤ 2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2 ∧
      (#(K ∩ S₁) = 2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2 ↔
        (v ∉ K → #(K ∩ S₁) = 1 ∨ #(K ∩ S₁) = 2))
    rw [hc1, hc2]
    exact ⟨by decide, by simp [hv]⟩
  · have hdisj : Disjoint (K ∩ S₁) (K ∩ S₂) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_inter, S₁, S₂, mem_neighborFinset, Finset.mem_filter] at hw1 hw2
      exact hw2.2.2 hw1.2
    have hunion : (K ∩ S₁) ∪ (K ∩ S₂) = K := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter, S₁, S₂, mem_neighborFinset, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hwK ↦ ?_⟩
      by_cases hadj : G.Adj v w
      · exact Or.inl ⟨hwK, hadj⟩
      · exact Or.inr ⟨hwK, fun h ↦ hv (h ▸ hwK), hadj⟩
    have hsum : #(K ∩ S₁) + #(K ∩ S₂) = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hKcl.card_eq]
    have hk_le : #(K ∩ S₁) ≤ 3 := by omega
    have hc2 : #(K ∩ S₂) = 3 - #(K ∩ S₁) := by omega
    change #(K ∩ S₁) ≤ 2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2 ∧
      (#(K ∩ S₁) = 2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2 ↔
        (v ∉ K → #(K ∩ S₁) = 1 ∨ #(K ∩ S₁) = 2))
    rw [hc2]
    rcases Nat.le_iff_lt_or_eq.mp hk_le with hlt | heq
    · interval_cases hk : #(K ∩ S₁)
      · exact ⟨by decide, by simp [hv]⟩
      · exact ⟨by decide, by simp [hv]⟩
      · exact ⟨by decide, by simp [hv]⟩
    · rw [heq]
      exact ⟨by decide, by simp [hv]⟩

private lemma sym2EdgeTriangleCount_le_bookSize {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    sym2EdgeTriangleCount G e ≤ G.bookSize := by
  induction e using Sym2.ind with
  | _ u v => exact edgeTriangleCount_le_bookSize (mem_edgeFinset.mp he)

private lemma sum_sym2EdgeTriangleCount_filter_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S), sym2EdgeTriangleCount G e ≤
      G.bookSize * #(G.edgeFinset.filter (·.toFinset ⊆ S)) := by
  calc ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S), sym2EdgeTriangleCount G e
      ≤ ∑ _e ∈ G.edgeFinset.filter (·.toFinset ⊆ S), G.bookSize :=
        Finset.sum_le_sum fun e he ↦
          sym2EdgeTriangleCount_le_bookSize (Finset.mem_filter.mp he).1
    _ = G.bookSize * #(G.edgeFinset.filter (·.toFinset ⊆ S)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Local charging inequality: for every vertex `v`,
`∑ u ∈ N(v), t_u ≤ bk(G) * (2 * t_v + s_v)`. -/
theorem sum_neighborFinset_vertexTriangleCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, vertexTriangleCount G u ≤
      G.bookSize * (2 * vertexTriangleCount G v + outsideEdgeCount G v) := by
  let S₁ : Finset V := G.neighborFinset v
  let S₂ : Finset V := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have h1 : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) ≤
      2 * ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S₁)).choose 2 +
        ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S₂)).choose 2 := by
    calc ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁)
        ≤ ∑ K ∈ G.cliqueFinset 3, (2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2) :=
          Finset.sum_le_sum fun K hK ↦ (card_inter_neighborFinset_le_two_mul_choose v hK).1
      _ = 2 * ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S₁)).choose 2 +
            ∑ K ∈ G.cliqueFinset 3, (#(K ∩ S₂)).choose 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have he1 : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e ≤
      G.bookSize * vertexTriangleCount G v := by
    refine (sum_sym2EdgeTriangleCount_filter_le G S₁).trans_eq ?_
    rw [vertexTriangleCount_def, card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm,
      card_edgeFinset_induce_eq_filter G S₁]
  have he2 : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e ≤
      G.bookSize * outsideEdgeCount G v := by
    have hset : {w : V | w ≠ v ∧ ¬ G.Adj v w} = (S₂ : Set V) := by
      ext w
      simp [S₂, and_comm]
    refine (sum_sym2EdgeTriangleCount_filter_le G S₂).trans_eq ?_
    rw [outsideEdgeCount_def, card_edgeFinset_induce_eq_of_eq hset,
      card_edgeFinset_induce_eq_filter G S₂]
  rw [sum_neighborFinset_vertexTriangleCount_eq_sum_cliqueFinset]
  rw [sum_choose_two_inter_eq_sum_sym2EdgeTriangleCount,
    sum_choose_two_inter_eq_sum_sym2EdgeTriangleCount] at h1
  calc ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁)
      ≤ 2 * ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e +
          ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e := h1
    _ ≤ 2 * (G.bookSize * vertexTriangleCount G v) + G.bookSize * outsideEdgeCount G v := by
        linarith
    _ = G.bookSize * (2 * vertexTriangleCount G v + outsideEdgeCount G v) := by ring

/-- Equality characterization in the local charging inequality at vertex `v`. -/
theorem sum_neighborFinset_vertexTriangleCount_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∑ u ∈ G.neighborFinset v, vertexTriangleCount G u =
        G.bookSize * (2 * vertexTriangleCount G v + outsideEdgeCount G v) ↔
      (∀ K ∈ G.cliqueFinset 3, v ∉ K →
        #(K ∩ G.neighborFinset v) = 1 ∨ #(K ∩ G.neighborFinset v) = 2) ∧
      (∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, G.Adj a b →
        edgeTriangleCount G a b = G.bookSize) ∧
      (∀ a b : V, a ≠ v → b ≠ v → ¬ G.Adj v a → ¬ G.Adj v b → G.Adj a b →
        edgeTriangleCount G a b = G.bookSize) := by
  let S₁ : Finset V := G.neighborFinset v
  let S₂ : Finset V := (Finset.univ.erase v).filter (¬ G.Adj v ·)
  have h1_le : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) ≤
      ∑ K ∈ G.cliqueFinset 3, (2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2) :=
    Finset.sum_le_sum fun K hK ↦ (card_inter_neighborFinset_le_two_mul_choose v hK).1
  have hsum_eq : ∑ K ∈ G.cliqueFinset 3, (2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2) =
      2 * ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e +
        ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_choose_two_inter_eq_sum_sym2EdgeTriangleCount,
      sum_choose_two_inter_eq_sum_sym2EdgeTriangleCount]
  have he1_le : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e ≤
      G.bookSize * vertexTriangleCount G v := by
    refine (sum_sym2EdgeTriangleCount_filter_le G S₁).trans_eq ?_
    rw [vertexTriangleCount_def, card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm,
      card_edgeFinset_induce_eq_filter G S₁]
  have he2_le : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e ≤
      G.bookSize * outsideEdgeCount G v := by
    have hset : {w : V | w ≠ v ∧ ¬ G.Adj v w} = (S₂ : Set V) := by
      ext w
      simp [S₂, and_comm]
    refine (sum_sym2EdgeTriangleCount_filter_le G S₂).trans_eq ?_
    rw [outsideEdgeCount_def, card_edgeFinset_induce_eq_of_eq hset,
      card_edgeFinset_induce_eq_filter G S₂]
  have hc1_eq : (∀ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁),
        sym2EdgeTriangleCount G e = G.bookSize) ↔
      (∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, G.Adj a b →
        edgeTriangleCount G a b = G.bookSize) := by
    constructor
    · intro h a ha b hb hab
      have he : s(a, b) ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁) :=
        Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, by
          simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, S₁, ha, hb]⟩
      simpa [sym2EdgeTriangleCount] using h s(a, b) he
    · intro h e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_edgeFinset] at he
        have hsub : s(a, b).toFinset ⊆ S₁ := he.2
        rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        simpa [sym2EdgeTriangleCount] using h a hsub.1 b hsub.2 he.1
  have hc2_eq : (∀ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂),
        sym2EdgeTriangleCount G e = G.bookSize) ↔
      (∀ a b : V, a ≠ v → b ≠ v → ¬ G.Adj v a → ¬ G.Adj v b → G.Adj a b →
        edgeTriangleCount G a b = G.bookSize) := by
    constructor
    · intro h a b hav hbv hna hnb hab
      have he : s(a, b) ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂) := by
        refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab, ?_⟩
        simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, S₂, hav, hbv, hna, hnb]
      simpa [sym2EdgeTriangleCount] using h s(a, b) he
    · intro h e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter, mem_edgeFinset] at he
        have hsub : s(a, b).toFinset ⊆ S₂ := he.2
        rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        simp only [S₂, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hsub
        simpa [sym2EdgeTriangleCount] using h a b hsub.1.1 hsub.2.1 hsub.1.2 hsub.2.2 he.1
  rw [sum_neighborFinset_vertexTriangleCount_eq_sum_cliqueFinset]
  constructor
  · intro heq
    have h1_le' : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) ≤
        2 * ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e +
          ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e :=
      h1_le.trans_eq hsum_eq
    have heq' : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) =
        2 * (G.bookSize * vertexTriangleCount G v) + G.bookSize * outsideEdgeCount G v := by
      rw [heq]; ring
    have hsplit : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) =
          ∑ K ∈ G.cliqueFinset 3, (2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2) ∧
        ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e =
          G.bookSize * vertexTriangleCount G v ∧
        ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e =
          G.bookSize * outsideEdgeCount G v :=
      ⟨by omega, by omega, by omega⟩
    refine ⟨?_, hc1_eq.mp ?_, hc2_eq.mp ?_⟩
    · intro K hK hvK
      have hK_eq := (Finset.sum_eq_sum_iff_of_le (fun K' hK' ↦
        (card_inter_neighborFinset_le_two_mul_choose v hK').1)).mp hsplit.1 K hK
      exact (card_inter_neighborFinset_le_two_mul_choose v hK).2.mp hK_eq hvK
    · have hsum_s1 : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e =
          ∑ _e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), G.bookSize := by
        rw [hsplit.2.1, Finset.sum_const, smul_eq_mul, mul_comm, vertexTriangleCount_def,
          card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm,
          card_edgeFinset_induce_eq_filter G S₁]
      exact (Finset.sum_eq_sum_iff_of_le (fun e he ↦
        sym2EdgeTriangleCount_le_bookSize (Finset.mem_filter.mp he).1)).mp hsum_s1
    · have hset : {w : V | w ≠ v ∧ ¬ G.Adj v w} = (S₂ : Set V) := by
        ext w
        simp [S₂, and_comm]
      have hsum_s2 : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e =
          ∑ _e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), G.bookSize := by
        rw [hsplit.2.2, Finset.sum_const, smul_eq_mul, mul_comm, outsideEdgeCount_def,
          card_edgeFinset_induce_eq_of_eq hset, card_edgeFinset_induce_eq_filter G S₂]
      exact (Finset.sum_eq_sum_iff_of_le (fun e he ↦
        sym2EdgeTriangleCount_le_bookSize (Finset.mem_filter.mp he).1)).mp hsum_s2
  · rintro ⟨hK_all, hS1_all, hS2_all⟩
    have hpt : ∑ K ∈ G.cliqueFinset 3, #(K ∩ S₁) =
        ∑ K ∈ G.cliqueFinset 3, (2 * (#(K ∩ S₁)).choose 2 + (#(K ∩ S₂)).choose 2) :=
      Finset.sum_congr rfl fun K hK ↦
        (card_inter_neighborFinset_le_two_mul_choose v hK).2.mpr (hK_all K hK)
    have he1_eq : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₁), sym2EdgeTriangleCount G e =
        G.bookSize * vertexTriangleCount G v := by
      have hcongr := Finset.sum_congr rfl (hc1_eq.mpr hS1_all)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, vertexTriangleCount_def,
        card_edgeFinset_induce_eq_of_eq (G.coe_neighborFinset v).symm,
        card_edgeFinset_induce_eq_filter G S₁]
    have he2_eq : ∑ e ∈ G.edgeFinset.filter (·.toFinset ⊆ S₂), sym2EdgeTriangleCount G e =
        G.bookSize * outsideEdgeCount G v := by
      have hset : {w : V | w ≠ v ∧ ¬ G.Adj v w} = (S₂ : Set V) := by
        ext w
        simp [S₂, and_comm]
      have hcongr := Finset.sum_congr rfl (hc2_eq.mpr hS2_all)
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm, outsideEdgeCount_def,
        card_edgeFinset_induce_eq_of_eq hset, card_edgeFinset_induce_eq_filter G S₂]
    rw [hpt, hsum_eq, he1_eq, he2_eq]
    ring

/-- Second basic relation: `λ * T ≤ bk(G) * (2 * T + S)` for any nonnegative
eigenvector `x` of `G.adjMatrix ℝ` with eigenvalue `G.adjSpectralRadius`. -/
theorem adjSpectralRadius_mul_weightedTriangles_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    G.adjSpectralRadius * weightedTriangles G x ≤
      (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) := by
  have hlhs : G.adjSpectralRadius * weightedTriangles G x =
      ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, (vertexTriangleCount G u : ℝ) := by
    rw [weightedTriangles_def]
    exact (sum_mul_sum_neighborFinset_eig G hx_eig (fun u ↦ (vertexTriangleCount G u : ℝ))).symm
  have hrhs : (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) =
      ∑ v : V, x v * ((G.bookSize : ℝ) *
        (2 * (vertexTriangleCount G v : ℝ) + (outsideEdgeCount G v : ℝ))) := by
    simp only [weightedTriangles_def, weightedOutsideEdges_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hlhs, hrhs]
  refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hx_nn v)
  exact_mod_cast sum_neighborFinset_vertexTriangleCount_le G v

/-- Equality characterization in `λ * T ≤ bk(G) * (2 * T + S)` when `x` is strictly positive. -/
theorem adjSpectralRadius_mul_weightedTriangles_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    G.adjSpectralRadius * weightedTriangles G x =
        (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) ↔
      ∀ v : V,
        (∀ K ∈ G.cliqueFinset 3, v ∉ K →
          #(K ∩ G.neighborFinset v) = 1 ∨ #(K ∩ G.neighborFinset v) = 2) ∧
        (∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, G.Adj a b →
          edgeTriangleCount G a b = G.bookSize) ∧
        (∀ a b : V, a ≠ v → b ≠ v → ¬ G.Adj v a → ¬ G.Adj v b → G.Adj a b →
          edgeTriangleCount G a b = G.bookSize) := by
  have hlhs : G.adjSpectralRadius * weightedTriangles G x =
      ∑ v : V, x v * ∑ u ∈ G.neighborFinset v, (vertexTriangleCount G u : ℝ) := by
    rw [weightedTriangles_def]
    exact (sum_mul_sum_neighborFinset_eig G hx_eig (fun u ↦ (vertexTriangleCount G u : ℝ))).symm
  have hrhs : (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) =
      ∑ v : V, x v * ((G.bookSize : ℝ) *
        (2 * (vertexTriangleCount G v : ℝ) + (outsideEdgeCount G v : ℝ))) := by
    simp only [weightedTriangles_def, weightedOutsideEdges_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hlhs, hrhs, Finset.sum_eq_sum_iff_of_le (fun v _ ↦ mul_le_mul_of_nonneg_left
    (by exact_mod_cast sum_neighborFinset_vertexTriangleCount_le G v) (hx_pos v).le)]
  refine ⟨fun h v ↦ ?_, fun h v _ ↦ ?_⟩
  · have hv := mul_left_cancel₀ (hx_pos v).ne' (h v (Finset.mem_univ v))
    have hv_nat : ∑ u ∈ G.neighborFinset v, vertexTriangleCount G u =
        G.bookSize * (2 * vertexTriangleCount G v + outsideEdgeCount G v) := by
      exact_mod_cast hv
    exact (sum_neighborFinset_vertexTriangleCount_eq_iff G v).mp hv_nat
  · have hv_nat := (sum_neighborFinset_vertexTriangleCount_eq_iff G v).mpr (h v)
    have hv_real : (∑ u ∈ G.neighborFinset v, (vertexTriangleCount G u : ℝ)) =
        (G.bookSize : ℝ) * (2 * (vertexTriangleCount G v : ℝ) + (outsideEdgeCount G v : ℝ)) := by
      exact_mod_cast hv_nat
    rw [hv_real]

/-- Third basic relation: `T ≤ bk(G) * λ / 2` for any nonnegative
`L^1`-normalized eigenvector `x` of `G.adjMatrix ℝ` with eigenvalue `G.adjSpectralRadius`. -/
theorem weightedTriangles_le_half_bookSize_mul_adjSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v)
    (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    weightedTriangles G x ≤ (G.bookSize : ℝ) * G.adjSpectralRadius / 2 := by
  have hdx := sum_mul_degree_eq_adjSpectralRadius G hx_sum hx_eig
  have h2tv : ∀ v : V, 2 * vertexTriangleCount G v ≤ G.bookSize * G.degree v := fun v ↦ by
    rw [two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount]
    calc ∑ u ∈ G.neighborFinset v, edgeTriangleCount G u v
        ≤ ∑ _u ∈ G.neighborFinset v, G.bookSize :=
          Finset.sum_le_sum fun u hu ↦
            edgeTriangleCount_le_bookSize ((G.mem_neighborFinset v u).mp hu).symm
      _ = G.bookSize * G.degree v := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
  have h2T : 2 * weightedTriangles G x ≤ (G.bookSize : ℝ) * G.adjSpectralRadius := by
    calc 2 * weightedTriangles G x
        = ∑ v : V, x v * (2 * (vertexTriangleCount G v : ℝ)) := by
          rw [weightedTriangles_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ ∑ v : V, x v * ((G.bookSize : ℝ) * (G.degree v : ℝ)) :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (by exact_mod_cast h2tv v) (hx_nn v)
      _ = (G.bookSize : ℝ) * ∑ v : V, x v * (G.degree v : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (G.bookSize : ℝ) * G.adjSpectralRadius := by rw [hdx]
  linarith

/-- Equality characterization in `T ≤ bk(G) * λ / 2` when `x` is strictly positive:
equality holds if and only if every edge of `G` lies in exactly `G.bookSize` triangles. -/
theorem weightedTriangles_eq_half_bookSize_mul_adjSpectralRadius_iff {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v)
    (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    weightedTriangles G x = (G.bookSize : ℝ) * G.adjSpectralRadius / 2 ↔
      ∀ u v : V, G.Adj u v → edgeTriangleCount G u v = G.bookSize := by
  have hdx := sum_mul_degree_eq_adjSpectralRadius G hx_sum hx_eig
  have h2tv : ∀ v : V, 2 * vertexTriangleCount G v ≤ G.bookSize * G.degree v := fun v ↦ by
    rw [two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount]
    calc ∑ u ∈ G.neighborFinset v, edgeTriangleCount G u v
        ≤ ∑ _u ∈ G.neighborFinset v, G.bookSize :=
          Finset.sum_le_sum fun u hu ↦
            edgeTriangleCount_le_bookSize ((G.mem_neighborFinset v u).mp hu).symm
      _ = G.bookSize * G.degree v := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
  have h2T_eq : (weightedTriangles G x = (G.bookSize : ℝ) * G.adjSpectralRadius / 2) ↔
      (∑ v : V, x v * (2 * (vertexTriangleCount G v : ℝ)) =
        ∑ v : V, x v * ((G.bookSize : ℝ) * (G.degree v : ℝ))) := by
    have hl : ∑ v : V, x v * (2 * (vertexTriangleCount G v : ℝ)) = 2 * weightedTriangles G x := by
      rw [weightedTriangles_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have hr : ∑ v : V, x v * ((G.bookSize : ℝ) * (G.degree v : ℝ)) =
        (G.bookSize : ℝ) * G.adjSpectralRadius := by
      rw [← hdx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hl, hr]
    constructor <;> intro h <;> linarith
  rw [h2T_eq, Finset.sum_eq_sum_iff_of_le (fun v _ ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast h2tv v) (hx_pos v).le)]
  constructor
  · intro h u v huv
    have hv := mul_left_cancel₀ (hx_pos v).ne' (h v (Finset.mem_univ v))
    have hv_real : (2 : ℝ) * (vertexTriangleCount G v : ℝ) =
        (G.bookSize : ℝ) * (G.degree v : ℝ) := by linarith
    have hv_nat_eq : 2 * vertexTriangleCount G v = G.bookSize * G.degree v := by
      exact_mod_cast hv_real
    have hv_nat : ∑ w ∈ G.neighborFinset v, edgeTriangleCount G w v =
        ∑ _w ∈ G.neighborFinset v, G.bookSize := by
      rw [← two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount, Finset.sum_const,
        G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm (G.degree v)]
      exact hv_nat_eq
    have hall := (Finset.sum_eq_sum_iff_of_le (fun w hw ↦
      edgeTriangleCount_le_bookSize ((G.mem_neighborFinset v w).mp hw).symm)).mp hv_nat
    exact hall u ((G.mem_neighborFinset v u).mpr huv.symm)
  · intro h v _
    have hv_nat : 2 * vertexTriangleCount G v = G.bookSize * G.degree v := by
      rw [two_mul_vertexTriangleCount_eq_sum_edgeTriangleCount]
      calc ∑ u ∈ G.neighborFinset v, edgeTriangleCount G u v
          = ∑ _u ∈ G.neighborFinset v, G.bookSize :=
            Finset.sum_congr rfl fun u hu ↦
              h u v ((G.mem_neighborFinset v u).mp hu).symm
        _ = G.bookSize * G.degree v := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
    have hv_real : 2 * (vertexTriangleCount G v : ℝ) = (G.bookSize : ℝ) * (G.degree v : ℝ) := by
      exact_mod_cast hv_nat
    rw [hv_real]

private lemma not_adj_of_vertexTriangleCount_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (ht : vertexTriangleCount G u = 0)
    {a b : V} (hua : G.Adj u a) (hub : G.Adj u b) : ¬ G.Adj a b := by
  classical
  intro hab
  have hmem : s(⟨a, hua⟩, ⟨b, hub⟩) ∈ (G.induce (G.neighborSet u)).edgeFinset :=
    mem_edgeFinset.mpr hab
  rw [vertexTriangleCount_def, Finset.card_eq_zero] at ht
  rw [ht] at hmem
  exact Finset.notMem_empty _ hmem

/-- Triangle positivity lemma: if `G` has `1 ≤ #G.edgeFinset`,
`#G.edgeFinset ≤ G.adjSpectralRadius ^ 2`, `¬ G.IsCompleteBipartite`, and `x` is a strictly
positive `L^1`-normalized Perron vector of `G`, then `0 < weightedTriangles G x`. -/
theorem weightedTriangles_pos_of_card_edgeFinset_le_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset)
    (hle : (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius ^ 2)
    (hnbip : ¬ G.IsCompleteBipartite)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    0 < weightedTriangles G x := by
  classical
  by_contra hnot
  have hT_nonneg : 0 ≤ weightedTriangles G x :=
    weightedTriangles_nonneg G fun v ↦ (hx_pos v).le
  have hT0 : weightedTriangles G x = 0 := le_antisymm (le_of_not_gt hnot) hT_nonneg
  have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
  have hS_nonneg : 0 ≤ weightedOutsideEdges G x :=
    weightedOutsideEdges_nonneg G fun v ↦ (hx_pos v).le
  have hS0 : weightedOutsideEdges G x = 0 := by linarith
  have ht_zero : ∀ v : V, vertexTriangleCount G v = 0 := fun v ↦ by
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
      mul_nonneg (hx_pos w).le (Nat.cast_nonneg _))).mp (by simpa [weightedTriangles_def] using hT0)
    have hv := (mul_eq_zero.mp (hsum v (Finset.mem_univ v))).resolve_left (hx_pos v).ne'
    exact_mod_cast hv
  have hs_zero : ∀ v : V, outsideEdgeCount G v = 0 := fun v ↦ by
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦
      mul_nonneg (hx_pos w).le (Nat.cast_nonneg _))).mp
      (by simpa [weightedOutsideEdges_def] using hS0)
    have hv := (mul_eq_zero.mp (hsum v (Finset.mem_univ v))).resolve_left (hx_pos v).ne'
    exact_mod_cast hv
  have hhit : ∀ w a b : V, G.Adj a b → G.Adj w a ∨ G.Adj w b := fun w ↦
    (outsideEdgeCount_eq_zero_iff G w).mp (hs_zero w)
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    let A : Set V := G.neighborSet u
    let B : Set V := G.neighborSet v
    apply hnbip
    refine ⟨A, B, ⟨v, huv⟩, ⟨u, huv.symm⟩, ?_, ?_, fun x y ↦ ⟨fun hxy ↦ ?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro w hwu hwv
      exact not_adj_of_vertexTriangleCount_eq_zero (ht_zero u) huv hwu hwv
    · ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true, A, B, mem_neighborSet]
      exact (hhit w u v huv).imp (fun h ↦ h.symm) (fun h ↦ h.symm)
    · have hxAB : x ∈ A ∨ x ∈ B := (hhit x u v huv).imp (fun h ↦ h.symm) (fun h ↦ h.symm)
      have hyAB : y ∈ A ∨ y ∈ B := (hhit y u v huv).imp (fun h ↦ h.symm) (fun h ↦ h.symm)
      rcases hxAB with hxA | hxB <;> rcases hyAB with hyA | hyB
      · exact absurd hxy (not_adj_of_vertexTriangleCount_eq_zero (ht_zero u) hxA hyA)
      · exact Or.inl ⟨hxA, hyB⟩
      · exact Or.inr ⟨hxB, hyA⟩
      · exact absurd hxy (not_adj_of_vertexTriangleCount_eq_zero (ht_zero v) hxB hyB)
    · have hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := fun a ha b hb ↦ by
        by_cases hav : a = v
        · exact hav ▸ hb
        · have hnav : ¬ G.Adj a v :=
            not_adj_of_vertexTriangleCount_eq_zero (ht_zero u) ha huv
          exact (hhit a v b hb).resolve_left hnav
      rintro (⟨hxA, hyB⟩ | ⟨hxB, hyA⟩)
      · exact hAB x hxA y hyB
      · exact (hAB y hyA x hxB).symm

/-- If `0 < weightedTriangles G x`, then `G` contains a triangle (`¬ G.CliqueFree 3`). -/
theorem not_cliqueFree_three_of_weightedTriangles_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ}
    (hT : 0 < weightedTriangles G x) :
    ¬ G.CliqueFree 3 := by
  classical
  intro hcf
  rw [weightedTriangles_eq_sum_cliqueFinset_three, hcf.cliqueFinset, Finset.sum_empty] at hT
  exact lt_irrefl 0 hT

/-- If `G` contains a triangle (`¬ G.CliqueFree 3`), then `1 ≤ G.bookSize`. -/
theorem one_le_bookSize_of_not_cliqueFree_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : ¬ G.CliqueFree 3) :
    1 ≤ G.bookSize := by
  have hne : (G.cliqueFinset 3).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, G.cliqueFinset_eq_empty_iff]
    exact hcf
  obtain ⟨K, hK⟩ := hne
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hK)
  have hc : c ∈ G.neighborFinset a ∩ G.neighborFinset b :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr hac, (G.mem_neighborFinset b c).mpr hbc⟩
  exact (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨c, hc⟩)).trans
    (card_inter_neighborFinset_le_bookSize hab)

/-- Connected-graph triangle existence: if `G` is connected, `1 ≤ #G.edgeFinset`,
`#G.edgeFinset ≤ G.adjSpectralRadius ^ 2`, and `¬ G.IsCompleteBipartite`, then `¬ G.CliqueFree 3`.
-/
theorem not_cliqueFree_three_of_card_edgeFinset_le_sq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hm : 1 ≤ #G.edgeFinset)
    (hle : (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius ^ 2)
    (hnbip : ¬ G.IsCompleteBipartite) :
    ¬ G.CliqueFree 3 := by
  classical
  obtain ⟨x, hx_pos, hx_sum, hx_eig⟩ := Connected.exists_pos_l1Unit_eigenvector hG
  exact not_cliqueFree_three_of_weightedTriangles_pos
    (weightedTriangles_pos_of_card_edgeFinset_le_sq hm hle hnbip hx_pos hx_sum hx_eig)

/-- Connected-graph booksize positivity: if `G` is connected,
`1 ≤ #G.edgeFinset`, `#G.edgeFinset ≤ G.adjSpectralRadius ^ 2`, and `¬ G.IsCompleteBipartite`,
then `1 ≤ G.bookSize`. -/
theorem one_le_bookSize_of_card_edgeFinset_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hm : 1 ≤ #G.edgeFinset)
    (hle : (#G.edgeFinset : ℝ) ≤ G.adjSpectralRadius ^ 2)
    (hnbip : ¬ G.IsCompleteBipartite) :
    1 ≤ G.bookSize :=
  one_le_bookSize_of_not_cliqueFree_three
    (not_cliqueFree_three_of_card_edgeFinset_le_sq hG hm hle hnbip)

/-- Spectral Bollobás–Nikiforov inequality:
`(3 * bk(G) - λ) * T ≥ bk(G) * (λ^2 - m)`. -/
theorem spectral_bollobas_nikiforov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx_nn : ∀ v, 0 ≤ x v) (hx_sum : ∑ v : V, x v = 1)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) :
    (G.bookSize : ℝ) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) ≤
      (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) * weightedTriangles G x := by
  have hTS := weightedTriangles_sub_weightedOutsideEdges G hx_sum hx_eig
  have hrho := adjSpectralRadius_mul_weightedTriangles_le G hx_nn hx_eig
  have hmul : (3 * (G.bookSize : ℝ) - G.adjSpectralRadius) * weightedTriangles G x -
      (G.bookSize : ℝ) * (G.adjSpectralRadius ^ 2 - (#G.edgeFinset : ℝ)) =
      (G.bookSize : ℝ) * (2 * weightedTriangles G x + weightedOutsideEdges G x) -
        G.adjSpectralRadius * weightedTriangles G x := by
    linear_combination (G.bookSize : ℝ) * hTS
  linarith

end ThreeBasicRelations

end SimpleGraph.SpectralBook
