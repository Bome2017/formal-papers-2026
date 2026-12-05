module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_20225.TightCore

import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
import PaperLib.Combinatorics.TrianglePacking.Basic

/-!
# Extremal and Tight Graph Families (`arXiv:2609.20225`, Section 3.2 & Table of Small Orders)

Formalizes the extremal graph families from Section 3.2 and the small-order tightness table from
Section 3.4 of Yongtao Li, Lele Liu, and Bo Ning, *The spectral Erdős book theorem: sharp bounds
and stability* (`arXiv:2609.20225`).

## Main declarations

- **Erdős–Faudree–Rousseau graphs `H_{s,t}`**:
  - `SimpleGraph.SpectralBook.k3TensorKs`, `_def`, `instDecidableRelK3TensorKsAdj`, `_adj`
  - `SimpleGraph.SpectralBook.efrGraph`, `_def`, `instDecidableRelEfrGraphAdj`, `_adj`
  - `SimpleGraph.SpectralBook.card_efrGraph`, `degree_efrGraph`, `isRegularOfDegree_efrGraph`,
    `adjSpectralRadius_efrGraph`, `card_edgeFinset_efrGraph`,
    `adjSpectralRadius_sq_sub_card_edgeFinset_efrGraph`, `card_inter_neighborFinset_efrGraph`,
    `bookSize_efrGraph`, `card_cliqueFinset_three_efrGraph`,
    `card_cliqueFinset_three_efrGraph_four`, `bookSize_efrGraph_eq_edgeSpectral`,
    `bookSize_efrGraph_eq_fixedOrder`, `isTight_efrGraph_four`,
    `adjSpectralRadius_turanGraph_two_lt_efrGraph`
- **Triangle-free regular joins `F ∨ K̄_r`**:
  - `SimpleGraph.SpectralBook.joinEmpty`, `_def`, `instDecidableRelJoinEmptyAdj`,
    `_adj_inl`, `_adj_inr`, `_adj_inl_inr`, `_adj_inr_inl`
  - `SimpleGraph.SpectralBook.card_edgeFinset_joinEmpty`,
    `card_inter_neighborFinset_joinEmpty`, `bookSize_joinEmpty`,
    `adjSpectralRadius_joinEmpty_eq`, `adjSpectralRadius_joinEmpty_sq`,
    `bookSize_joinEmpty_eq_edgeSpectral`
- **Triangular prism blow-ups `Y_{p,q}`**:
  - `SimpleGraph.SpectralBook.prismBase`, `_def`, `instDecidableRelPrismBaseAdj`, `_adj`
  - `SimpleGraph.SpectralBook.prismBlowUp`, `_def`, `instDecidableRelPrismBlowUpAdj`, `_adj`
  - `SimpleGraph.SpectralBook.card_prismBlowUp`, `card_edgeFinset_prismBlowUp`,
    `bookSize_prismBlowUp`, `card_cliqueFinset_three_prismBlowUp`,
    `card_cliqueFinset_three_prismBlowUp_two_mul`, `isTight_prismBlowUp_self`
- **Complement of the icosahedron `Ī_{12}(t)`**:
  - `SimpleGraph.SpectralBook.icosaComplementRel`, `icosaComplement`, `_def`,
    `instDecidableRelIcosaComplementAdj`, `_adj`
  - `SimpleGraph.SpectralBook.icosaComplementBlowUp`, `_def`,
    `instDecidableRelIcosaComplementBlowUpAdj`, `_adj`
  - `SimpleGraph.SpectralBook.icosaComplement_properties`,
    `icosaComplement_compl_isIcosahedronLocal`, `isTight_icosaComplement`,
    `isTight_icosaComplementBlowUp`, `card_cliqueFinset_three_icosaComplementBlowUp`
- **Two-parameter tight family `J(a, b)`**:
  - `SimpleGraph.SpectralBook.jBaseAdj`, `jBase`, `_def`, `instDecidableRelJBaseAdj`,
    `_adj_grid`, `_adj_grid_row`, `_adj_row_grid`, `_adj_grid_col`, `_adj_col_grid`, `_adj_aux`
  - `SimpleGraph.SpectralBook.jWeight`, `_def`, `jGraph`, `_def`, `instDecidableRelJGraphAdj`,
    `_adj`
  - `SimpleGraph.SpectralBook.card_jGraph`, `degree_jGraph`, `card_inter_neighborFinset_jGraph`,
    `card_cliqueFinset_three_jGraph`, `isTight_jGraph`, `jGraph_iso_efrGraph`, `jGraph_iso_comm`,
    `not_iso_jGraph`
- **Linearly many tight graphs and small orders**:
  - `SimpleGraph.SpectralBook.exists_tight_of_six_dvd`, `many_tight_graphs`,
    `tight_small_orders_witnesses`

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- Section 3.2: `\label{ex:EFR}`, `\label{prop:many}`.
- Section 3.4: `\label{tab:tight-small}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph.SpectralBook

private lemma six_mul_card_cliqueFinset_three_eq_sum_codegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * #(G.cliqueFinset 3) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, #(G.neighborFinset v ∩ G.neighborFinset u) := by
  have hsum := G.sum_vertexCliqueCount_eq_mul_card_cliqueFinset 3
  have h2v : ∀ u : V, 2 * G.vertexCliqueCount 3 u =
      ∑ v ∈ G.neighborFinset u, #(G.neighborFinset v ∩ G.neighborFinset u) := fun u ↦ by
    rw [G.vertexCliqueCount_three_eq_card_edgeFinset_induce,
      ← (G.induce (G.neighborSet u)).sum_degrees_eq_twice_card_edges]
    have hdeg : ∀ v : G.neighborSet u,
        (G.induce (G.neighborSet u)).degree v = #(G.neighborFinset v.1 ∩ G.neighborFinset u) :=
      fun v ↦ by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset v.1 w.1).mpr ((mem_neighborFinset _ v w).mp hw),
              (G.mem_neighborFinset u w.1).mpr w.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ by
            rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
            exact ⟨⟨w, hw.2⟩, (mem_neighborFinset (G.induce (G.neighborSet u)) v
              ⟨w, hw.2⟩).mpr hw.1, rfl⟩)
    simp_rw [hdeg]
    refine Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ (G.mem_neighborFinset u v.1).mpr v.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (G.mem_neighborFinset u v).mp hv⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have h6 : 6 * #(G.cliqueFinset 3) = 2 * ∑ u : V, G.vertexCliqueCount 3 u := by omega
  rw [h6, Finset.mul_sum, Finset.sum_congr rfl fun u _ ↦ h2v u]

/-! ### 1. Erdős–Faudree–Rousseau Graphs `H_{s,t}` -/

section EFR

/-- The tensor product `K₃ ⊗ K_s` on `Fin 3 × Fin s`, where `(i, j)` and `(k, l)` are adjacent iff
`i ≠ k` and `j ≠ l`. -/
def k3TensorKs (s : ℕ) : SimpleGraph (Fin 3 × Fin s) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.k3TensorKs`. -/
theorem k3TensorKs_def (s : ℕ) :
    k3TensorKs s = {
      Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2 ≠ v.2
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩
    } := rfl

/-- Decidability of adjacency in `k3TensorKs s`. -/
instance instDecidableRelK3TensorKsAdj (s : ℕ) : DecidableRel (k3TensorKs s).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2 ≠ v.2))

@[simp, grind =]
theorem k3TensorKs_adj {s : ℕ} {u v : Fin 3 × Fin s} :
    (k3TensorKs s).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 := Iff.rfl

/-- The Erdős–Faudree–Rousseau graph `H_{s,t}` on `(Fin 3 × Fin s) × Fin t`, defined as the
balanced `t`-blow-up of `K₃ ⊗ K_s`. -/
def efrGraph (s t : ℕ) : SimpleGraph ((Fin 3 × Fin s) × Fin t) :=
  balancedBlowUp (k3TensorKs s) t

/-- Definitional unfolding of `SimpleGraph.SpectralBook.efrGraph`. -/
theorem efrGraph_def (s t : ℕ) : efrGraph s t = balancedBlowUp (k3TensorKs s) t := rfl

/-- Decidability of adjacency in `efrGraph s t`. -/
instance instDecidableRelEfrGraphAdj (s t : ℕ) : DecidableRel (efrGraph s t).Adj :=
  instDecidableRelBalancedBlowUpAdj (k3TensorKs s) t

@[simp, grind =]
theorem efrGraph_adj {s t : ℕ} {x y : (Fin 3 × Fin s) × Fin t} :
    (efrGraph s t).Adj x y ↔ x.1.1 ≠ y.1.1 ∧ x.1.2 ≠ y.1.2 := Iff.rfl

private lemma card_filter_ne_fin {n : ℕ} (a : Fin n) :
    #(Finset.univ.filter fun b : Fin n ↦ a ≠ b) = n - 1 := by
  have h : Finset.univ.filter (fun b : Fin n ↦ a ≠ b) = Finset.univ.erase a := by
    ext b; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ne_two_fin {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    #(Finset.univ.filter fun c : Fin n ↦ a ≠ c ∧ b ≠ c) = n - 2 := by
  have h : Finset.univ.filter (fun c : Fin n ↦ a ≠ c ∧ b ≠ c) =
      (Finset.univ.erase a).erase b := by ext c; simp [ne_comm, and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

private lemma degree_k3TensorKs (s : ℕ) (u : Fin 3 × Fin s) :
    (k3TensorKs s).degree u = 2 * (s - 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hset : Finset.univ.filter (fun v : Fin 3 × Fin s ↦ (k3TensorKs s).Adj u v) =
      (Finset.univ.filter fun i : Fin 3 ↦ u.1 ≠ i) ×ˢ
        (Finset.univ.filter fun j : Fin s ↦ u.2 ≠ j) := by ext v; simp [k3TensorKs_adj]
  rw [hset, Finset.card_product, card_filter_ne_fin, card_filter_ne_fin]

private lemma card_inter_neighborFinset_k3TensorKs {s : ℕ} {u v : Fin 3 × Fin s}
    (huv : (k3TensorKs s).Adj u v) :
    #((k3TensorKs s).neighborFinset u ∩ (k3TensorKs s).neighborFinset v) = s - 2 := by
  have hset : (k3TensorKs s).neighborFinset u ∩ (k3TensorKs s).neighborFinset v =
      (Finset.univ.filter fun i : Fin 3 ↦ u.1 ≠ i ∧ v.1 ≠ i) ×ˢ
        (Finset.univ.filter fun j : Fin s ↦ u.2 ≠ j ∧ v.2 ≠ j) := by
    ext w; simp only [mem_inter, mem_neighborFinset, k3TensorKs_adj, mem_product, mem_filter,
      mem_univ, true_and]; tauto
  rw [hset, Finset.card_product, card_filter_ne_two_fin huv.1, card_filter_ne_two_fin huv.2]
  simp

private lemma card_edgeFinset_k3TensorKs (s : ℕ) :
    #(k3TensorKs s).edgeFinset = 3 * s * (s - 1) := by
  have h2 := (k3TensorKs s).sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : Fin 3 × Fin s, (k3TensorKs s).degree u = 2 * (3 * s * (s - 1)) := by
    simp_rw [degree_k3TensorKs]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      smul_eq_mul]; ring
  omega

private lemma card_cliqueFinset_three_k3TensorKs (s : ℕ) :
    #((k3TensorKs s).cliqueFinset 3) = s * (s - 1) * (s - 2) := by
  have h6 := six_mul_card_cliqueFinset_three_eq_sum_codegree (k3TensorKs s)
  have hrow : ∀ u : Fin 3 × Fin s,
      (∑ v ∈ (k3TensorKs s).neighborFinset u,
        #((k3TensorKs s).neighborFinset v ∩ (k3TensorKs s).neighborFinset u)) =
        2 * (s - 1) * (s - 2) := fun u ↦ by
    have hpt : ∀ v ∈ (k3TensorKs s).neighborFinset u,
        #((k3TensorKs s).neighborFinset v ∩ (k3TensorKs s).neighborFinset u) = s - 2 :=
      fun v hv ↦ card_inter_neighborFinset_k3TensorKs ((mem_neighborFinset _ _ _).mp hv).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_neighborFinset_eq_degree,
      degree_k3TensorKs, smul_eq_mul]
  simp_rw [hrow] at h6
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul] at h6
  have hcalc : 3 * s * (2 * (s - 1) * (s - 2)) = 6 * (s * (s - 1) * (s - 2)) := by ring
  omega

private lemma bookSize_k3TensorKs {s : ℕ} (hs : 2 ≤ s) :
    (k3TensorKs s).bookSize = s - 2 := by
  refine le_antisymm ?_ ?_
  · rw [bookSize_def]
    exact Finset.sup_le fun p hp ↦ (card_inter_neighborFinset_k3TensorKs (mem_filter.mp hp).2).le
  · let u : Fin 3 × Fin s := (0, ⟨0, by omega⟩)
    let v : Fin 3 × Fin s := (1, ⟨1, by omega⟩)
    have hadj : (k3TensorKs s).Adj u v := by simp [u, v, k3TensorKs_adj, Fin.ext_iff]
    simpa [card_inter_neighborFinset_k3TensorKs hadj] using
      card_inter_neighborFinset_le_bookSize hadj

/-- The number of vertices of `efrGraph s t` equals `3 * s * t`. -/
theorem card_efrGraph (s t : ℕ) : Fintype.card ((Fin 3 × Fin s) × Fin t) = 3 * s * t := by
  simp [Fintype.card_prod]

/-- Every vertex of `efrGraph s t` has degree `2 * (s - 1) * t`. -/
theorem degree_efrGraph (s t : ℕ) (x : (Fin 3 × Fin s) × Fin t) :
    (efrGraph s t).degree x = 2 * (s - 1) * t := by
  change (balancedBlowUp (k3TensorKs s) t).degree x = _
  rw [degree_balancedBlowUp, degree_k3TensorKs]; ring

/-- `efrGraph s t` is `2 * (s - 1) * t`-regular. -/
theorem isRegularOfDegree_efrGraph (s t : ℕ) :
    (efrGraph s t).IsRegularOfDegree (2 * (s - 1) * t) := degree_efrGraph s t

/-- For `1 ≤ s` and `1 ≤ t`, the adjacency spectral radius of `efrGraph s t` equals
`2 * (s - 1) * t`. -/
theorem adjSpectralRadius_efrGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (efrGraph s t).adjSpectralRadius = 2 * ((s : ℝ) - 1) * (t : ℝ) := by
  have : Nonempty ((Fin 3 × Fin s) × Fin t) := ⟨((0, ⟨0, hs⟩), ⟨0, ht⟩)⟩
  rw [(isRegularOfDegree_efrGraph s t).adjSpectralRadius_eq]
  push_cast [Nat.cast_sub hs]; ring

/-- The number of edges of `efrGraph s t` equals `3 * s * (s - 1) * t ^ 2`. -/
theorem card_edgeFinset_efrGraph (s t : ℕ) :
    #(efrGraph s t).edgeFinset = 3 * s * (s - 1) * t ^ 2 := by
  change #(balancedBlowUp (k3TensorKs s) t).edgeFinset = _
  rw [card_edgeFinset_balancedBlowUp, card_edgeFinset_k3TensorKs]; ring

/-- For `1 ≤ s` and `1 ≤ t`, `λ(H_{s,t})^2 - m(H_{s,t}) = (s - 1)(s - 4)t^2`. -/
theorem adjSpectralRadius_sq_sub_card_edgeFinset_efrGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (efrGraph s t).adjSpectralRadius ^ 2 - (#(efrGraph s t).edgeFinset : ℝ) =
      ((s : ℝ) - 1) * ((s : ℝ) - 4) * (t : ℝ) ^ 2 := by
  rw [adjSpectralRadius_efrGraph hs ht, card_edgeFinset_efrGraph]
  push_cast [Nat.cast_sub hs]; ring

/-- Every edge of `efrGraph s t` lies in exactly `(s - 2) * t` triangles. -/
theorem card_inter_neighborFinset_efrGraph {s t : ℕ} {x y : (Fin 3 × Fin s) × Fin t}
    (hxy : (efrGraph s t).Adj x y) :
    #((efrGraph s t).neighborFinset x ∩ (efrGraph s t).neighborFinset y) = (s - 2) * t := by
  change #((balancedBlowUp (k3TensorKs s) t).neighborFinset x ∩
    (balancedBlowUp (k3TensorKs s) t).neighborFinset y) = _
  rw [card_inter_neighborFinset_balancedBlowUp, card_inter_neighborFinset_k3TensorKs hxy]; ring

/-- For `2 ≤ s` and `1 ≤ t`, the book size of `efrGraph s t` equals `(s - 2) * t`. -/
theorem bookSize_efrGraph {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    (efrGraph s t).bookSize = (s - 2) * t := by
  change (balancedBlowUp (k3TensorKs s) t).bookSize = _
  rw [bookSize_balancedBlowUp (k3TensorKs s) ht, bookSize_k3TensorKs hs]; ring

/-- The number of triangles in `efrGraph s t` equals `s * (s - 1) * (s - 2) * t ^ 3`. -/
theorem card_cliqueFinset_three_efrGraph (s t : ℕ) :
    #((efrGraph s t).cliqueFinset 3) = s * (s - 1) * (s - 2) * t ^ 3 := by
  change #((balancedBlowUp (k3TensorKs s) t).cliqueFinset 3) = _
  rw [card_cliqueFinset_three_balancedBlowUp, card_cliqueFinset_three_k3TensorKs]; ring

/-- The number of triangles in `efrGraph 4 t` equals `24 * t ^ 3`. -/
theorem card_cliqueFinset_three_efrGraph_four (t : ℕ) :
    #((efrGraph 4 t).cliqueFinset 3) = 24 * t ^ 3 := by
  rw [card_cliqueFinset_three_efrGraph]

/-- For `2 ≤ s` and `1 ≤ t`, `efrGraph s t` attains equality in the edge-spectral book bound
`bk(H_{s,t}) = λ(H_{s,t}) - 2 * m(H_{s,t}) / (3 * λ(H_{s,t}))`. -/
theorem bookSize_efrGraph_eq_edgeSpectral {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    ((efrGraph s t).bookSize : ℝ) =
      (efrGraph s t).adjSpectralRadius -
        2 * (#(efrGraph s t).edgeFinset : ℝ) / (3 * (efrGraph s t).adjSpectralRadius) := by
  have hs1 : 1 ≤ s := by omega
  rw [bookSize_efrGraph hs ht, adjSpectralRadius_efrGraph hs1 ht, card_edgeFinset_efrGraph]
  have hs_sub : (s : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs]
  have ht_ne : (t : ℝ) ≠ 0 := by linarith [show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
  push_cast [Nat.cast_sub hs, Nat.cast_sub hs1]
  field_simp [hs_sub, ht_ne]; ring

/-- For `2 ≤ s` and `1 ≤ t`, `efrGraph s t` attains equality in the fixed-order spectral book term
`bk(H_{s,t}) = λ(H_{s,t}) - n / 3`. -/
theorem bookSize_efrGraph_eq_fixedOrder {s t : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    ((efrGraph s t).bookSize : ℝ) =
      (efrGraph s t).adjSpectralRadius -
        (Fintype.card ((Fin 3 × Fin s) × Fin t) : ℝ) / 3 := by
  have hs1 : 1 ≤ s := by omega
  rw [bookSize_efrGraph hs ht, adjSpectralRadius_efrGraph hs1 ht, card_efrGraph]
  push_cast [Nat.cast_sub hs]; ring

/-- For `1 ≤ t`, the graph `efrGraph 4 t = H_{4,t}` is tight. -/
theorem isTight_efrGraph_four {t : ℕ} (ht : 1 ≤ t) : IsTight (efrGraph 4 t) := by
  refine ⟨fun x ↦ ?_, fun hcf ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [degree_efrGraph, card_efrGraph]; omega
  · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by
      rw [card_cliqueFinset_three_efrGraph_four]; exact Nat.mul_pos (by decide) (pow_pos ht 3))
    exact hcf T (mem_cliqueFinset_iff.mp hT)
  · right; rw [card_inter_neighborFinset_efrGraph hxy, card_efrGraph]; omega

/-- For `5 ≤ s` and `1 ≤ t`, `efrGraph s t` strictly exceeds the bipartite Turán spectral
threshold: `λ(T_{3st, 2}) < λ(H_{s,t})`. -/
theorem adjSpectralRadius_turanGraph_two_lt_efrGraph {s t : ℕ} (hs : 5 ≤ s) (ht : 1 ≤ t) :
    (turanGraph (3 * s * t) 2).adjSpectralRadius < (efrGraph s t).adjSpectralRadius := by
  classical
  have hcf : (turanGraph (3 * s * t) 2).CliqueFree (2 + 1) :=
    turanGraph_cliqueFree (n := 3 * s * t) (r := 2) zero_lt_two
  have htur := hcf.adjSpectralRadius_le_one_sub_inv_mul_card (by decide : 1 ≤ 2)
  rw [Fintype.card_fin] at htur
  rw [adjSpectralRadius_efrGraph (by omega) ht]
  have hs_real : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  push_cast at htur; nlinarith

end EFR

/-! ### 2. Joins `F ∨ K̄_r` of Regular Triangle-Free Graphs -/

section JoinEmpty

variable {V : Type*}

/-- The join `F ∨ K̄_r` on `V ⊕ Fin r`, connecting every vertex of `F` to `r` pairwise nonadjacent
new vertices. -/
def joinEmpty (F : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) :=
  F.join (⊥ : SimpleGraph (Fin r))

/-- Definitional unfolding of `SimpleGraph.SpectralBook.joinEmpty`. -/
theorem joinEmpty_def (F : SimpleGraph V) (r : ℕ) :
    joinEmpty F r = F.join (⊥ : SimpleGraph (Fin r)) := rfl

/-- Decidability of adjacency in `joinEmpty F r`. -/
instance instDecidableRelJoinEmptyAdj (F : SimpleGraph V) [DecidableRel F.Adj] (r : ℕ) :
    DecidableRel (joinEmpty F r).Adj :=
  instDecidableRelJoinAdj F (⊥ : SimpleGraph (Fin r))

@[simp, grind =]
theorem joinEmpty_adj_inl {F : SimpleGraph V} {r : ℕ} {u v : V} :
    (joinEmpty F r).Adj (.inl u) (.inl v) ↔ F.Adj u v := Iff.rfl

@[simp, grind =]
theorem joinEmpty_adj_inr {F : SimpleGraph V} {r : ℕ} {i j : Fin r} :
    (joinEmpty F r).Adj (.inr i) (.inr j) ↔ False := Iff.rfl

@[simp, grind .]
theorem joinEmpty_adj_inl_inr {F : SimpleGraph V} {r : ℕ} (u : V) (i : Fin r) :
    (joinEmpty F r).Adj (.inl u) (.inr i) := trivial

@[simp, grind .]
theorem joinEmpty_adj_inr_inl {F : SimpleGraph V} {r : ℕ} (i : Fin r) (u : V) :
    (joinEmpty F r).Adj (.inr i) (.inl u) := trivial

/-- If `F` is `r`-regular on `V`, then `2 * #(joinEmpty F r).edgeFinset = 3 * |V| * r`. -/
theorem card_edgeFinset_joinEmpty [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj] {r : ℕ}
    (hreg : F.IsRegularOfDegree r) :
    2 * #(joinEmpty F r).edgeFinset = 3 * Fintype.card V * r := by
  have hjoin := card_edgeFinset_join (G := F) (H := (⊥ : SimpleGraph (Fin r)))
  change #(joinEmpty F r).edgeFinset = _ at hjoin
  have h2F : 2 * #F.edgeFinset = Fintype.card V * r := by
    rw [← F.sum_degrees_eq_twice_card_edges]
    simp [hreg.degree_eq, Finset.sum_const, smul_eq_mul]
  rw [Fintype.card_fin] at hjoin
  have hbot : ∀ H : SimpleGraph (Fin r), [DecidableRel H.Adj] →
      H = ⊥ → #H.edgeFinset = 0 := fun H _ hH ↦ by subst hH; simp
  have hb0 := hbot (⊥ : SimpleGraph (Fin r)) rfl
  linarith

/-- If `F` is `r`-regular and triangle-free, then every edge of `joinEmpty F r` lies in exactly
`r` triangles. -/
theorem card_inter_neighborFinset_joinEmpty [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {r : ℕ} (hreg : F.IsRegularOfDegree r) (htf : F.CliqueFree 3)
    {x y : V ⊕ Fin r} (hxy : (joinEmpty F r).Adj x y) :
    #((joinEmpty F r).neighborFinset x ∩ (joinEmpty F r).neighborFinset y) = r := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      have huv : F.Adj u v := hxy
      have hset : (joinEmpty F r).neighborFinset (.inl u) ∩
          (joinEmpty F r).neighborFinset (.inl v) =
          (Finset.univ : Finset (Fin r)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (w | i)
        · simp only [mem_inter, mem_neighborFinset, joinEmpty_adj_inl, mem_map, mem_univ,
            Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false, not_and]
          exact fun huw hvw ↦ htf {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, huw, hvw⟩)
        · simp
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    | inr i =>
      have hset : (joinEmpty F r).neighborFinset (.inl u) ∩
          (joinEmpty F r).neighborFinset (.inr i) =
          (F.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (w | j) <;> simp [mem_neighborFinset]
      rw [hset, Finset.card_map, card_neighborFinset_eq_degree, hreg u]
  | inr i =>
    cases y with
    | inl v =>
      have hset : (joinEmpty F r).neighborFinset (.inr i) ∩
          (joinEmpty F r).neighborFinset (.inl v) =
          (F.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext (w | j) <;> simp [mem_neighborFinset]
      rw [hset, Finset.card_map, card_neighborFinset_eq_degree, hreg v]
    | inr j => exact False.elim hxy

/-- If `V` is nonempty, `1 ≤ r`, and `F` is `r`-regular and triangle-free, then
`(joinEmpty F r).bookSize = r`. -/
theorem bookSize_joinEmpty [Fintype V] [DecidableEq V] [Nonempty V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {r : ℕ} (hr : 1 ≤ r) (hreg : F.IsRegularOfDegree r)
    (htf : F.CliqueFree 3) :
    (joinEmpty F r).bookSize = r := by
  refine le_antisymm ?_ ?_
  · rw [bookSize_def]
    exact Finset.sup_le fun p hp ↦
      (card_inter_neighborFinset_joinEmpty hreg htf (mem_filter.mp hp).2).le
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    have hadj : (joinEmpty F r).Adj (.inl u₀) (.inr ⟨0, hr⟩) := joinEmpty_adj_inl_inr u₀ ⟨0, hr⟩
    simpa [card_inter_neighborFinset_joinEmpty hreg htf hadj] using
      card_inter_neighborFinset_le_bookSize hadj

/-- Exact spectral radius formula for `joinEmpty F r`: if `V` is nonempty, `1 ≤ r`, and `F` is
`r`-regular on `N = Fintype.card V` vertices, then
`λ(F ∨ K̄_r) = (r + √(r^2 + 4 * N * r)) / 2`. -/
theorem adjSpectralRadius_joinEmpty_eq [Fintype V] [Nonempty V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {r : ℕ} (hr : 1 ≤ r) (hreg : F.IsRegularOfDegree r) :
    (joinEmpty F r).adjSpectralRadius =
      ((r : ℝ) + Real.sqrt ((r : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ) * (r : ℝ))) / 2 := by
  set N : ℝ := (Fintype.card V : ℝ)
  set rr : ℝ := (r : ℝ)
  set lam : ℝ := (rr + Real.sqrt (rr ^ 2 + 4 * N * rr)) / 2
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hr_pos : 0 < rr := Nat.cast_pos.mpr hr
  have hdisc_nonneg : 0 ≤ rr ^ 2 + 4 * N * rr := by positivity
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; linarith [Real.sqrt_nonneg (rr ^ 2 + 4 * N * rr)]
  have hquad : lam ^ 2 - rr * lam - N * rr = 0 := by
    dsimp only [lam]; nlinarith [Real.sq_sqrt hdisc_nonneg]
  let x : V ⊕ Fin r → ℝ := Sum.elim (fun _ ↦ lam) (fun _ ↦ N)
  have hx_pos : ∀ z : V ⊕ Fin r, 0 < x z := fun z ↦ by cases z <;> assumption
  have hnn : ∀ z w : V ⊕ Fin r, 0 ≤ (joinEmpty F r).adjMatrix ℝ z w := fun z w ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hAx : (joinEmpty F r).adjMatrix ℝ *ᵥ x = lam • x := by
    ext z
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sum_type]
    cases z with
    | inl u =>
      have hleft : (∑ v : V, if (joinEmpty F r).Adj (.inl u) (.inl v) then x (.inl v) else 0) =
          rr * lam := by
        have hflt : (∑ v : V, if F.Adj u v then lam else 0) = ∑ _v ∈ F.neighborFinset u, lam := by
          rw [neighborFinset_eq_filter, Finset.sum_filter]
        change (∑ v : V, if F.Adj u v then lam else 0) = rr * lam
        rw [hflt, Finset.sum_const, card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul]
      have hright : (∑ i : Fin r,
          if (joinEmpty F r).Adj (.inl u) (.inr i) then x (.inr i) else 0) = rr * N := by
        simp [x, rr, Finset.sum_const]
      rw [hleft, hright]; simp only [x, Sum.elim_inl]; linarith
    | inr i =>
      have hleft : (∑ v : V, if (joinEmpty F r).Adj (.inr i) (.inl v) then x (.inl v) else 0) =
          N * lam := by simp [x, N, Finset.sum_const]
      have hright : (∑ j : Fin r,
          if (joinEmpty F r).Adj (.inr i) (.inr j) then x (.inr j) else 0) = 0 := by simp
      rw [hleft, hright, add_zero]; simp [x, mul_comm]
  have : Nonempty (V ⊕ Fin r) := ⟨Sum.inr ⟨0, hr⟩⟩
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hx_pos hAx

/-- Quadratic equation satisfied by the spectral radius of `joinEmpty F r`:
`λ^2 - r * λ - |V| * r = 0`. -/
theorem adjSpectralRadius_joinEmpty_sq [Fintype V] [Nonempty V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {r : ℕ} (hr : 1 ≤ r) (hreg : F.IsRegularOfDegree r) :
    (joinEmpty F r).adjSpectralRadius ^ 2 - (r : ℝ) * (joinEmpty F r).adjSpectralRadius -
      (Fintype.card V : ℝ) * (r : ℝ) = 0 := by
  rw [adjSpectralRadius_joinEmpty_eq hr hreg]
  have hdisc : 0 ≤ (r : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ) * (r : ℝ) := by positivity
  nlinarith [Real.sq_sqrt hdisc]

/-- For an `r`-regular triangle-free graph `F` on `1 ≤ |V| ≤ 6 * r` vertices (`1 ≤ r`), the join
`F ∨ K̄_r` attains equality in the edge-spectral book bound `bk = λ - 2 * m / (3 * λ)` and
satisfies the Nosal threshold `m ≤ λ ^ 2`. -/
theorem bookSize_joinEmpty_eq_edgeSpectral [Fintype V] [DecidableEq V] [Nonempty V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V ≤ 6 * r) (hreg : F.IsRegularOfDegree r) (htf : F.CliqueFree 3) :
    ((joinEmpty F r).bookSize : ℝ) =
        (joinEmpty F r).adjSpectralRadius -
          2 * (#(joinEmpty F r).edgeFinset : ℝ) / (3 * (joinEmpty F r).adjSpectralRadius) ∧
      (#(joinEmpty F r).edgeFinset : ℝ) ≤ (joinEmpty F r).adjSpectralRadius ^ 2 := by
  have hlam_eq := adjSpectralRadius_joinEmpty_eq hr hreg
  have hquad := adjSpectralRadius_joinEmpty_sq hr hreg
  set lam : ℝ := (joinEmpty F r).adjSpectralRadius
  have h2m : (2 * #(joinEmpty F r).edgeFinset : ℝ) = 3 * (Fintype.card V : ℝ) * (r : ℝ) := by
    exact_mod_cast card_edgeFinset_joinEmpty hreg
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hlam_pos : 0 < lam := by
    rw [hlam_eq]; linarith [Real.sqrt_nonneg ((r : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ) * (r : ℝ))]
  have hm_eq : (#(joinEmpty F r).edgeFinset : ℝ) =
      3 * (Fintype.card V : ℝ) * (r : ℝ) / 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [bookSize_joinEmpty hr hreg htf, hm_eq]
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'
    field_simp [hlam_ne]; linarith
  · have hN_le : (Fintype.card V : ℝ) ≤ 6 * (r : ℝ) := by exact_mod_cast hcard
    have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsq_le : ((Fintype.card V : ℝ) - (r : ℝ)) ^ 2 ≤
        (r : ℝ) ^ 2 + 4 * (Fintype.card V : ℝ) * (r : ℝ) := by nlinarith
    have hlam_ge : (Fintype.card V : ℝ) / 2 ≤ lam := by
      rw [hlam_eq]; linarith [Real.le_sqrt_of_sq_le hsq_le]
    rw [hm_eq]; nlinarith

end JoinEmpty

/-! ### 3. Triangular Prism Blow-Ups `Y_{p,q}` -/

section Prism

/-- The triangular prism `K₃ □ K₂` on `Fin 2 × Fin 3`: two triangles `(0, i)` and `(1, i)` joined
by the matching `(0, i) ~ (1, i)`. -/
def prismBase : SimpleGraph (Fin 2 × Fin 3) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.prismBase`. -/
theorem prismBase_def :
    prismBase = {
      Adj := fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩
    } := rfl

/-- Decidability of adjacency in `prismBase`. -/
instance instDecidableRelPrismBaseAdj : DecidableRel prismBase.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)))

@[simp, grind =]
theorem prismBase_adj {u v : Fin 2 × Fin 3} :
    prismBase.Adj u v ↔ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2) := Iff.rfl

/-- The triangular prism blow-up `Y_{p,q}` obtained by replacing the vertices of the two triangles
of `prismBase` with independent sets of sizes `p` and `q`. -/
def prismBlowUp (p q : ℕ) :
    SimpleGraph ((v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q)) :=
  blowUp prismBase (fun v ↦ if v.1 = 0 then p else q)

/-- Definitional unfolding of `SimpleGraph.SpectralBook.prismBlowUp`. -/
theorem prismBlowUp_def (p q : ℕ) :
    prismBlowUp p q = blowUp prismBase (fun v ↦ if v.1 = 0 then p else q) := rfl

/-- Decidability of adjacency in `prismBlowUp p q`. -/
instance instDecidableRelPrismBlowUpAdj (p q : ℕ) : DecidableRel (prismBlowUp p q).Adj :=
  instDecidableRelBlowUpAdj prismBase (fun v ↦ if v.1 = 0 then p else q)

@[simp, grind =]
theorem prismBlowUp_adj {p q : ℕ}
    {x y : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q)} :
    (prismBlowUp p q).Adj x y ↔ prismBase.Adj x.1 y.1 := Iff.rfl

/-- The number of vertices of `prismBlowUp p q` equals `3 * (p + q)`. -/
theorem card_prismBlowUp (p q : ℕ) :
    Fintype.card ((v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q)) = 3 * (p + q) := by
  rw [card_blowUp, Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, Fin.sum_univ_three]; ring

private lemma sum_neighborFinset_prismWeight (p q : ℕ) (u : Fin 2 × Fin 3) :
    ∑ v ∈ prismBase.neighborFinset u, (if v.1 = 0 then p else q) =
      if u.1 = 0 then 2 * p + q else 2 * q + p := by
  rcases u with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, prismBase_adj] <;> ring

private lemma sum_inter_neighborFinset_prismWeight (p q : ℕ) {u v : Fin 2 × Fin 3}
    (huv : prismBase.Adj u v) :
    ∑ w ∈ prismBase.neighborFinset u ∩ prismBase.neighborFinset v, (if w.1 = 0 then p else q) =
      if u.1 = v.1 then (if u.1 = 0 then p else q) else 0 := by
  have hinter : prismBase.neighborFinset u ∩ prismBase.neighborFinset v =
      Finset.univ.filter fun w ↦ prismBase.Adj u w ∧ prismBase.Adj v w := by
    ext w; simp [mem_neighborFinset]
  rw [hinter, Finset.sum_filter, Fintype.sum_prod_type]
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals try (exfalso; revert huv; decide)
  all_goals simp [Fin.sum_univ_two, Fin.sum_univ_three]

private lemma degree_prismBlowUp (p q : ℕ)
    (x : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q)) :
    (prismBlowUp p q).degree x = if x.1.1 = 0 then 2 * p + q else 2 * q + p := by
  change (blowUp prismBase (fun v ↦ if v.1 = 0 then p else q)).degree x = _
  rw [degree_blowUp, sum_neighborFinset_prismWeight]

private lemma card_inter_neighborFinset_prismBlowUp {p q : ℕ}
    {x y : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q)}
    (hxy : (prismBlowUp p q).Adj x y) :
    #((prismBlowUp p q).neighborFinset x ∩ (prismBlowUp p q).neighborFinset y) =
      if x.1.1 = y.1.1 then (if x.1.1 = 0 then p else q) else 0 := by
  change #((blowUp prismBase (fun v ↦ if v.1 = 0 then p else q)).neighborFinset x ∩
    (blowUp prismBase (fun v ↦ if v.1 = 0 then p else q)).neighborFinset y) = _
  rw [card_inter_neighborFinset_blowUp, sum_inter_neighborFinset_prismWeight p q hxy]

/-- The number of edges of `prismBlowUp p q` equals `3 * p ^ 2 + 3 * p * q + 3 * q ^ 2`. -/
theorem card_edgeFinset_prismBlowUp (p q : ℕ) :
    #(prismBlowUp p q).edgeFinset = 3 * p ^ 2 + 3 * p * q + 3 * q ^ 2 := by
  have h2 := two_mul_card_edgeFinset_blowUp prismBase (fun v ↦ if v.1 = 0 then p else q)
  change 2 * #(prismBlowUp p q).edgeFinset = _ at h2
  simp_rw [sum_neighborFinset_prismWeight] at h2
  rw [Fintype.sum_prod_type] at h2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one] at h2
  linarith

/-- For `1 ≤ p` and `1 ≤ q`, the book size of `prismBlowUp p q` equals `max p q`. -/
theorem bookSize_prismBlowUp {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (prismBlowUp p q).bookSize = max p q := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [bookSize_def]
    refine Finset.sup_le fun e he ↦ ?_
    rw [card_inter_neighborFinset_prismBlowUp (mem_filter.mp he).2]; split_ifs <;> omega
  · let x : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q) := ⟨(0, 0), ⟨0, by simpa⟩⟩
    let y : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q) := ⟨(0, 1), ⟨0, by simpa⟩⟩
    have hadj : (prismBlowUp p q).Adj x y := by simp [x, y, prismBlowUp_adj, prismBase_adj]
    have hle := card_inter_neighborFinset_le_bookSize hadj
    rw [card_inter_neighborFinset_prismBlowUp hadj] at hle; simpa [x, y] using hle
  · let x : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q) := ⟨(1, 0), ⟨0, by simpa⟩⟩
    let y : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q) := ⟨(1, 1), ⟨0, by simpa⟩⟩
    have hadj : (prismBlowUp p q).Adj x y := by simp [x, y, prismBlowUp_adj, prismBase_adj]
    have hle := card_inter_neighborFinset_le_bookSize hadj
    rw [card_inter_neighborFinset_prismBlowUp hadj] at hle; simpa [x, y] using hle

/-- The number of triangles in `prismBlowUp p q` equals `p ^ 3 + q ^ 3`. -/
theorem card_cliqueFinset_three_prismBlowUp (p q : ℕ) :
    #((prismBlowUp p q).cliqueFinset 3) = p ^ 3 + q ^ 3 := by
  have h6 := six_mul_card_cliqueFinset_three_eq_sum_codegree (prismBlowUp p q)
  have htv : ∀ x : (v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then p else q),
      (∑ y ∈ (prismBlowUp p q).neighborFinset x,
        #((prismBlowUp p q).neighborFinset y ∩ (prismBlowUp p q).neighborFinset x)) =
        2 * (if x.1.1 = 0 then p ^ 2 else q ^ 2) := fun x ↦ by
    have hpt : ∀ y ∈ (prismBlowUp p q).neighborFinset x,
        #((prismBlowUp p q).neighborFinset y ∩ (prismBlowUp p q).neighborFinset x) =
          if y.1.1 = x.1.1 then (if y.1.1 = 0 then p else q) else 0 := fun y hy ↦
      card_inter_neighborFinset_prismBlowUp ((mem_neighborFinset _ _ _).mp hy).symm
    rw [Finset.sum_congr rfl hpt, neighborFinset_eq_filter, Finset.sum_filter, Fintype.sum_sigma]
    have hrow : ∀ u : Fin 2 × Fin 3,
        (∑ _i : Fin (if u.1 = 0 then p else q),
          if (prismBlowUp p q).Adj x ⟨u, _i⟩ then
            (if u.1 = x.1.1 then (if u.1 = 0 then p else q) else 0) else 0) =
        if prismBase.Adj x.1 u then
          (if u.1 = 0 then p else q) *
            (if u.1 = x.1.1 then (if u.1 = 0 then p else q) else 0) else 0 := fun u ↦ by
      by_cases hu : prismBase.Adj x.1 u
      · simp only [prismBlowUp_adj, hu, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      · simp only [prismBlowUp_adj, hu, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Fintype.sum_prod_type]
    rcases x with ⟨⟨a, b⟩, _⟩
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
  simp_rw [htv] at h6
  rw [Fintype.sum_sigma, Fintype.sum_prod_type] at h6
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.sum_univ_two,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h6
  have hcalc : p * (2 * p ^ 2) + p * (2 * p ^ 2) + p * (2 * p ^ 2) +
      (q * (2 * q ^ 2) + q * (2 * q ^ 2) + q * (2 * q ^ 2)) = 6 * (p ^ 3 + q ^ 3) := by ring
  omega

/-- The number of triangles in `prismBlowUp (2 * t) (2 * t)` equals `16 * t ^ 3`. -/
theorem card_cliqueFinset_three_prismBlowUp_two_mul (t : ℕ) :
    #((prismBlowUp (2 * t) (2 * t)).cliqueFinset 3) = 16 * t ^ 3 := by
  rw [card_cliqueFinset_three_prismBlowUp]; ring

/-- For `1 ≤ k`, the balanced triangular prism blow-up `prismBlowUp k k` is tight. -/
theorem isTight_prismBlowUp_self {k : ℕ} (hk : 1 ≤ k) : IsTight (prismBlowUp k k) := by
  refine ⟨fun x ↦ ?_, fun hcf ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [degree_prismBlowUp, card_prismBlowUp]; split_ifs <;> omega
  · have hpos : 0 < #((prismBlowUp k k).cliqueFinset 3) := by
      rw [card_cliqueFinset_three_prismBlowUp]
      have : 0 < k ^ 3 := Nat.pow_pos hk
      omega
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
    exact hcf T (mem_cliqueFinset_iff.mp hT)
  · rw [card_inter_neighborFinset_prismBlowUp hxy, card_prismBlowUp]
    split_ifs
    · right; omega
    · right; omega
    · left; rfl

end Prism

/-! ### 4. Complement of the Icosahedron `Ī_{12}(t)` -/

section Icosahedron

/-- Boolean adjacency predicate on `Fin 12` defining the complement `Ī₁₂` of the icosahedron. -/
def icosaComplementRel (u v : Fin 12) : Bool :=
  let d := (v.1 + 12 - u.1) % 12
  d == 1 || d == 11 || d == 6 ||
    (u.1 % 2 == 1 && (d == 2 || d == 10 || d == 3)) ||
    (u.1 % 2 == 0 && (d == 4 || d == 8 || d == 9))

/-- The complement `Ī₁₂` of the icosahedron on `Fin 12`, a `6`-regular graph with `36` edges and
`20` triangles whose six antipodal diameters lie in `0` triangles and whose remaining `30` edges
each lie in `2` triangles. -/
def icosaComplement : SimpleGraph (Fin 12) where
  Adj u v := icosaComplementRel u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.icosaComplement`. -/
theorem icosaComplement_def :
    icosaComplement = {
      Adj := fun u v ↦ icosaComplementRel u v = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩
    } := rfl

/-- Decidability of adjacency in `icosaComplement`. -/
instance instDecidableRelIcosaComplementAdj : DecidableRel icosaComplement.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (icosaComplementRel u v = true))

/-- Adjacency characterization of `icosaComplement` in terms of modular difference on `Fin 12`. -/
@[simp]
theorem icosaComplement_adj {u v : Fin 12} :
    icosaComplement.Adj u v ↔
      let d := (v.1 + 12 - u.1) % 12
      d = 1 ∨ d = 11 ∨ d = 6 ∨
        (u.1 % 2 = 1 ∧ (d = 2 ∨ d = 10 ∨ d = 3)) ∨
        (u.1 % 2 = 0 ∧ (d = 4 ∨ d = 8 ∨ d = 9)) := by
  change icosaComplementRel u v = true ↔ _
  simp only [icosaComplementRel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  tauto

/-- Structural verification of `icosaComplement`: it is `6`-regular, has `36` edges, has `20`
triangles, and every edge lies in `0` or `2` triangles (with `0` precisely on the six antipodal
diameters `|u - v| ≡ 6 (mod 12)`). -/
theorem icosaComplement_properties :
    icosaComplement.IsRegularOfDegree 6 ∧
      #icosaComplement.edgeFinset = 36 ∧
      #(icosaComplement.cliqueFinset 3) = 20 ∧
      ∀ u v : Fin 12, icosaComplement.Adj u v →
        #(icosaComplement.neighborFinset u ∩ icosaComplement.neighborFinset v) =
          if (v.1 + 12 - u.1) % 12 = 6 then 0 else 2 := by
  have hrel : ∀ a b : Fin 12, icosaComplement.Adj a b ↔ icosaComplementRel a b = true :=
    fun _ _ ↦ Iff.rfl
  have hreg_dec : ∀ v : Fin 12,
      #(Finset.univ.filter fun w : Fin 12 ↦ icosaComplementRel v w = true) = 6 := by decide
  have hreg : icosaComplement.IsRegularOfDegree 6 := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]; exact hreg_dec v
  have hcodeg_dec : ∀ u v : Fin 12, icosaComplementRel u v = true →
      #(Finset.univ.filter fun w : Fin 12 ↦
          icosaComplementRel u w = true ∧ icosaComplementRel v w = true) =
        if (v.1 + 12 - u.1) % 12 = 6 then 0 else 2 := by decide
  have hcodeg : ∀ u v : Fin 12, icosaComplement.Adj u v →
      #(icosaComplement.neighborFinset u ∩ icosaComplement.neighborFinset v) =
        if (v.1 + 12 - u.1) % 12 = 6 then 0 else 2 := fun u v huv ↦ by
    have hinter : icosaComplement.neighborFinset u ∩ icosaComplement.neighborFinset v =
        Finset.univ.filter fun w : Fin 12 ↦
          icosaComplementRel u w = true ∧ icosaComplementRel v w = true := by
      ext w; simp only [mem_inter, mem_neighborFinset, mem_filter, mem_univ, true_and, hrel]
    rw [hinter]; exact hcodeg_dec u v huv
  have hedges : #icosaComplement.edgeFinset = 36 := by
    have h2 := icosaComplement.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 12, icosaComplement.degree v = 72 := by
      simp [hreg.degree_eq, Finset.sum_const]
    omega
  have hval_dec : ∀ u : Fin 12,
      (∑ v : Fin 12, if icosaComplementRel u v = true then
        (if (u.1 + 12 - v.1) % 12 = 6 then 0 else 2) else 0) = 10 := by decide
  have htri : #(icosaComplement.cliqueFinset 3) = 20 := by
    have h6 := six_mul_card_cliqueFinset_three_eq_sum_codegree icosaComplement
    have htv : ∀ u : Fin 12,
        (∑ v ∈ icosaComplement.neighborFinset u,
          #(icosaComplement.neighborFinset v ∩ icosaComplement.neighborFinset u)) = 10 :=
      fun u ↦ by
        have hpt : ∀ v ∈ icosaComplement.neighborFinset u,
            #(icosaComplement.neighborFinset v ∩ icosaComplement.neighborFinset u) =
              if (u.1 + 12 - v.1) % 12 = 6 then 0 else 2 := fun v hv ↦
          hcodeg v u ((mem_neighborFinset _ _ _).mp hv).symm
        rw [Finset.sum_congr rfl hpt, neighborFinset_eq_filter, Finset.sum_filter]
        exact hval_dec u
    simp_rw [htv] at h6; simp [Finset.sum_const] at h6; omega
  exact ⟨hreg, hedges, htri, hcodeg⟩

/-- The complement `icosaComplementᶜ` is locally `C₅`: every vertex has degree `5`, and every
neighborhood in `icosaComplementᶜ` is `2`-regular (so every neighborhood is a `5`-cycle, uniquely
characterizing the icosahedron). -/
theorem icosaComplement_compl_isIcosahedronLocal :
    icosaComplementᶜ.IsRegularOfDegree 5 ∧
      ∀ u v : Fin 12, icosaComplementᶜ.Adj u v →
        #(icosaComplementᶜ.neighborFinset u ∩ icosaComplementᶜ.neighborFinset v) = 2 := by
  have hreg_dec : ∀ v : Fin 12,
      #(Finset.univ.filter fun w : Fin 12 ↦ v ≠ w ∧ icosaComplementRel v w = false) = 5 := by
    decide
  have hcodeg_dec : ∀ u v : Fin 12, u ≠ v ∧ icosaComplementRel u v = false →
      #(Finset.univ.filter fun w : Fin 12 ↦
          (u ≠ w ∧ icosaComplementRel u w = false) ∧
            (v ≠ w ∧ icosaComplementRel v w = false)) = 2 := by decide
  have hcompl_iff : ∀ a b : Fin 12, icosaComplementᶜ.Adj a b ↔
      a ≠ b ∧ icosaComplementRel a b = false := fun a b ↦ by
    rw [compl_adj]; change (a ≠ b ∧ ¬ icosaComplementRel a b = true) ↔ _; simp
  refine ⟨fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp_rw [hcompl_iff]; exact hreg_dec v
  · have hinter : icosaComplementᶜ.neighborFinset u ∩ icosaComplementᶜ.neighborFinset v =
        Finset.univ.filter fun w : Fin 12 ↦
          (u ≠ w ∧ icosaComplementRel u w = false) ∧
            (v ≠ w ∧ icosaComplementRel v w = false) := by
      ext w; simp [mem_neighborFinset, hcompl_iff]
    rw [hinter]; exact hcodeg_dec u v ((hcompl_iff u v).mp huv)

/-- `icosaComplement` is tight. -/
theorem isTight_icosaComplement : IsTight icosaComplement := by
  obtain ⟨hreg, -, htri, hcodeg⟩ := icosaComplement_properties
  refine ⟨fun v ↦ by rw [hreg v]; decide, fun hcf ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < #(icosaComplement.cliqueFinset 3))
    exact hcf T (mem_cliqueFinset_iff.mp hT)
  · rw [hcodeg u v huv]; split_ifs
    · left; rfl
    · right; decide

/-- The balanced `t`-blow-up `Ī₁₂(t)` of the complement of the icosahedron. -/
def icosaComplementBlowUp (t : ℕ) : SimpleGraph (Fin 12 × Fin t) :=
  balancedBlowUp icosaComplement t

/-- Definitional unfolding of `SimpleGraph.SpectralBook.icosaComplementBlowUp`. -/
theorem icosaComplementBlowUp_def (t : ℕ) :
    icosaComplementBlowUp t = balancedBlowUp icosaComplement t := rfl

/-- Decidability of adjacency in `icosaComplementBlowUp t`. -/
instance instDecidableRelIcosaComplementBlowUpAdj (t : ℕ) :
    DecidableRel (icosaComplementBlowUp t).Adj :=
  instDecidableRelBalancedBlowUpAdj icosaComplement t

@[simp, grind =]
theorem icosaComplementBlowUp_adj {t : ℕ} {x y : Fin 12 × Fin t} :
    (icosaComplementBlowUp t).Adj x y ↔ icosaComplement.Adj x.1 y.1 := Iff.rfl

/-- For `1 ≤ t`, `icosaComplementBlowUp t` is tight. -/
theorem isTight_icosaComplementBlowUp {t : ℕ} (ht : 1 ≤ t) :
    IsTight (icosaComplementBlowUp t) :=
  isTight_balancedBlowUp isTight_icosaComplement ht

/-- The number of triangles in `icosaComplementBlowUp t` equals `20 * t ^ 3`. -/
theorem card_cliqueFinset_three_icosaComplementBlowUp (t : ℕ) :
    #((icosaComplementBlowUp t).cliqueFinset 3) = 20 * t ^ 3 := by
  change #((balancedBlowUp icosaComplement t).cliqueFinset 3) = _
  rw [card_cliqueFinset_three_balancedBlowUp, icosaComplement_properties.2.2.1]; ring

end Icosahedron

/-! ### 5. The Two-Parameter Tight Family `J(a, b)` -/

section JFamily

/-- Adjacency relation on `(Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)` for the `15`-vertex base graph `J*`.
-/
def jBaseAdj :
    ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) → ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) → Prop
  | .inl (i, j), .inl (k, l) => i ≠ k ∧ j ≠ l
  | .inl (i, _), .inr (.inl k) => i ≠ k
  | .inr (.inl k), .inl (i, _) => k ≠ i
  | .inl (_, j), .inr (.inr l) => j ≠ l
  | .inr (.inr l), .inl (_, j) => l ≠ j
  | .inr _, .inr _ => False

/-- The `15`-vertex base graph `J*` on `(Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)`:
`(i, j)` and `(k, l)` are adjacent iff `i ≠ k ∧ j ≠ l`, `r_k` (`Sum.inr (Sum.inl k)`) is adjacent
to `(i, j)` iff `i ≠ k`, `c_l` (`Sum.inr (Sum.inr l)`) is adjacent to `(i, j)` iff `j ≠ l`, and
`{r_k, c_l}` is an independent set. -/
def jBase : SimpleGraph ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) where
  Adj := jBaseAdj
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨i, j⟩ | (k | l) <;> rcases v with ⟨i', j'⟩ | (k' | l')
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨i, j⟩ | (k | l)
    · exact h.1 rfl
    · exact h
    · exact h⟩

/-- Definitional unfolding of `SimpleGraph.SpectralBook.jBase`. -/
theorem jBase_def :
    jBase = {
      Adj := jBaseAdj
      symm := jBase.symm
      loopless := jBase.loopless
    } := rfl

/-- Decidability of adjacency in `jBase`. -/
instance instDecidableRelJBaseAdj : DecidableRel jBase.Adj := fun u v ↦ by
  change Decidable (jBaseAdj u v)
  rcases u with ⟨i, j⟩ | (k | l) <;> rcases v with ⟨i', j'⟩ | (k' | l') <;>
    dsimp only [jBaseAdj] <;> infer_instance

@[simp, grind =]
theorem jBase_adj_grid {i j k l : Fin 3} :
    jBase.Adj (.inl (i, j)) (.inl (k, l)) ↔ i ≠ k ∧ j ≠ l := Iff.rfl

@[simp, grind =]
theorem jBase_adj_grid_row {i j k : Fin 3} :
    jBase.Adj (.inl (i, j)) (.inr (.inl k)) ↔ i ≠ k := Iff.rfl

@[simp, grind =]
theorem jBase_adj_row_grid {i j k : Fin 3} :
    jBase.Adj (.inr (.inl k)) (.inl (i, j)) ↔ k ≠ i := Iff.rfl

@[simp, grind =]
theorem jBase_adj_grid_col {i j l : Fin 3} :
    jBase.Adj (.inl (i, j)) (.inr (.inr l)) ↔ j ≠ l := Iff.rfl

@[simp, grind =]
theorem jBase_adj_col_grid {i j l : Fin 3} :
    jBase.Adj (.inr (.inr l)) (.inl (i, j)) ↔ l ≠ j := Iff.rfl

@[simp, grind =]
theorem jBase_adj_aux {u v : Fin 3 ⊕ Fin 3} :
    jBase.Adj (.inr u) (.inr v) ↔ False := by
  rcases u with k | l <;> rcases v with k' | l' <;> rfl

/-- Vertex weight function for `jGraph a b`: `a + b` on the `3 × 3` grid, `a` on the three row
vertices `r_k`, and `b` on the three column vertices `c_l`. -/
def jWeight (a b : ℕ) : ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) → ℕ
  | .inl _ => a + b
  | .inr (.inl _) => a
  | .inr (.inr _) => b

/-- Definitional unfolding of `SimpleGraph.SpectralBook.jWeight`. -/
theorem jWeight_def (a b : ℕ) :
    jWeight a b = fun v ↦ match v with
      | .inl _ => a + b
      | .inr (.inl _) => a
      | .inr (.inr _) => b := rfl

/-- The two-parameter tight graph `J(a, b)` defined as `blowUp jBase (jWeight a b)`. -/
def jGraph (a b : ℕ) :
    SimpleGraph ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) :=
  blowUp jBase (jWeight a b)

/-- Definitional unfolding of `SimpleGraph.SpectralBook.jGraph`. -/
theorem jGraph_def (a b : ℕ) : jGraph a b = blowUp jBase (jWeight a b) := rfl

/-- Decidability of adjacency in `jGraph a b`. -/
instance instDecidableRelJGraphAdj (a b : ℕ) : DecidableRel (jGraph a b).Adj :=
  instDecidableRelBlowUpAdj jBase (jWeight a b)

@[simp, grind =]
theorem jGraph_adj {a b : ℕ}
    {x y : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)} :
    (jGraph a b).Adj x y ↔ jBase.Adj x.1 y.1 := Iff.rfl

/-- The number of vertices of `jGraph a b` equals `12 * (a + b)`. -/
theorem card_jGraph (a b : ℕ) :
    Fintype.card ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) =
      12 * (a + b) := by
  rw [card_blowUp, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [jWeight]; ring

private lemma sum_neighborFinset_jWeight (a b : ℕ) (u : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) :
    ∑ v ∈ jBase.neighborFinset u, jWeight a b v = 6 * (a + b) := by
  have hdec : ∀ u : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
      (∑ v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
        if jBase.Adj u v then jWeight 1 0 v else 0) = 6 ∧
      (∑ v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
        if jBase.Adj u v then jWeight 0 1 v else 0) = 6 := by decide
  have hw_lin : ∀ v, jWeight a b v = a * jWeight 1 0 v + b * jWeight 0 1 v := by
    rintro (⟨i, j⟩ | (k | l)) <;> simp [jWeight]
  rw [neighborFinset_eq_filter, Finset.sum_filter]
  have hpt : ∀ v, (if jBase.Adj u v then jWeight a b v else 0) =
      a * (if jBase.Adj u v then jWeight 1 0 v else 0) +
        b * (if jBase.Adj u v then jWeight 0 1 v else 0) := fun v ↦ by
    split_ifs <;> simp [hw_lin]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, (hdec u).1, (hdec u).2]; ring

private lemma sum_inter_neighborFinset_jWeight (a b : ℕ)
    {u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)} (huv : jBase.Adj u v) :
    ∑ z ∈ jBase.neighborFinset u ∩ jBase.neighborFinset v, jWeight a b z = 2 * (a + b) := by
  have hdec : ∀ u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3), jBase.Adj u v →
      (∑ z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
        if jBase.Adj u z ∧ jBase.Adj v z then jWeight 1 0 z else 0) = 2 ∧
      (∑ z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
        if jBase.Adj u z ∧ jBase.Adj v z then jWeight 0 1 z else 0) = 2 := by decide
  have hw_lin : ∀ z, jWeight a b z = a * jWeight 1 0 z + b * jWeight 0 1 z := by
    rintro (⟨i, j⟩ | (k | l)) <;> simp [jWeight]
  have hinter : jBase.neighborFinset u ∩ jBase.neighborFinset v =
      Finset.univ.filter fun z ↦ jBase.Adj u z ∧ jBase.Adj v z := by
    ext z; simp [mem_neighborFinset]
  rw [hinter, Finset.sum_filter]
  have hpt : ∀ z, (if jBase.Adj u z ∧ jBase.Adj v z then jWeight a b z else 0) =
      a * (if jBase.Adj u z ∧ jBase.Adj v z then jWeight 1 0 z else 0) +
        b * (if jBase.Adj u z ∧ jBase.Adj v z then jWeight 0 1 z else 0) := fun z ↦ by
    split_ifs <;> simp [hw_lin]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, (hdec u v huv).1, (hdec u v huv).2]; ring

/-- Every vertex of `jGraph a b` has degree `6 * (a + b)`. -/
theorem degree_jGraph (a b : ℕ)
    (x : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) :
    (jGraph a b).degree x = 6 * (a + b) := by
  change (blowUp jBase (jWeight a b)).degree x = _
  rw [degree_blowUp, sum_neighborFinset_jWeight]

/-- Every edge of `jGraph a b` lies in exactly `2 * (a + b)` triangles. -/
theorem card_inter_neighborFinset_jGraph {a b : ℕ}
    {x y : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)}
    (hxy : (jGraph a b).Adj x y) :
    #((jGraph a b).neighborFinset x ∩ (jGraph a b).neighborFinset y) = 2 * (a + b) := by
  change #((blowUp jBase (jWeight a b)).neighborFinset x ∩
    (blowUp jBase (jWeight a b)).neighborFinset y) = _
  rw [card_inter_neighborFinset_blowUp, sum_inter_neighborFinset_jWeight a b hxy]

/-- The number of triangles in `jGraph a b` equals `24 * (a + b) ^ 3`. -/
theorem card_cliqueFinset_three_jGraph (a b : ℕ) :
    #((jGraph a b).cliqueFinset 3) = 24 * (a + b) ^ 3 := by
  have h6 := six_mul_card_cliqueFinset_three_eq_sum_codegree (jGraph a b)
  have htv : ∀ x : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v),
      (∑ y ∈ (jGraph a b).neighborFinset x,
        #((jGraph a b).neighborFinset y ∩ (jGraph a b).neighborFinset x)) =
        12 * (a + b) ^ 2 := fun x ↦ by
    have hpt : ∀ y ∈ (jGraph a b).neighborFinset x,
        #((jGraph a b).neighborFinset y ∩ (jGraph a b).neighborFinset x) = 2 * (a + b) :=
      fun y hy ↦ card_inter_neighborFinset_jGraph ((mem_neighborFinset _ _ _).mp hy).symm
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, card_neighborFinset_eq_degree,
      degree_jGraph, smul_eq_mul]; ring
  simp_rw [htv] at h6
  rw [Finset.sum_const, Finset.card_univ, card_jGraph, smul_eq_mul] at h6
  have hcalc : 12 * (a + b) * (12 * (a + b) ^ 2) = 6 * (24 * (a + b) ^ 3) := by ring
  omega

/-- For `1 ≤ a + b`, the graph `jGraph a b` is tight. -/
theorem isTight_jGraph {a b : ℕ} (hab : 1 ≤ a + b) : IsTight (jGraph a b) := by
  refine ⟨fun x ↦ ?_, fun hcf ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [degree_jGraph, card_jGraph]; omega
  · obtain ⟨T, hT⟩ := Finset.card_pos.mp (by
      rw [card_cliqueFinset_three_jGraph]; exact Nat.mul_pos (by decide) (pow_pos hab 3))
    exact hcf T (mem_cliqueFinset_iff.mp hT)
  · right; rw [card_inter_neighborFinset_jGraph hxy, card_jGraph]; omega

/-- Identifying `r_i` with `(i, 3)` yields a graph isomorphism `jGraph w 0 ≃g efrGraph 4 w`. -/
theorem jGraph_iso_efrGraph (w : ℕ) :
    Nonempty (jGraph w 0 ≃g efrGraph 4 w) := by
  let toFun : ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight w 0 v)) →
      (Fin 3 × Fin 4) × Fin w
    | ⟨.inl (i, j), k⟩ => ((i, ⟨j.1, by omega⟩), ⟨k.1, k.2⟩)
    | ⟨.inr (.inl i), k⟩ => ((i, ⟨3, by decide⟩), ⟨k.1, k.2⟩)
    | ⟨.inr (.inr _), k⟩ => absurd k.2 (by simp [jWeight])
  let invFun : (Fin 3 × Fin 4) × Fin w →
      ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight w 0 v))
    | ((i, j), k) =>
        if hj : j.1 < 3 then ⟨.inl (i, ⟨j.1, hj⟩), ⟨k.1, k.2⟩⟩
        else ⟨.inr (.inl i), ⟨k.1, k.2⟩⟩
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨(⟨i, j⟩ | (i | j)), k⟩
    · simp [toFun, invFun, j.2]
    · simp [toFun, invFun]
    · exact absurd k.2 (by simp [jWeight])
  · rintro ⟨⟨i, j⟩, k⟩
    by_cases hj : j.1 < 3
    · simp [invFun, toFun, hj]
    · have hj3 : j = ⟨3, by decide⟩ := Fin.ext (by
        have hlt : j.1 < 4 := j.isLt
        change j.1 = 3
        omega)
      subst hj3; simp [invFun, toFun]
  · rintro ⟨(⟨i, j⟩ | (i | j)), k⟩ ⟨(⟨i', j'⟩ | (i' | j')), k'⟩
    · simp only [Equiv.coe_fn_mk, efrGraph_adj, jGraph_adj, jBase_adj_grid, toFun, ne_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (by subst h; rfl)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 (Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h))⟩⟩
    · simp only [Equiv.coe_fn_mk, efrGraph_adj, jGraph_adj, jBase_adj_grid_row, toFun, ne_eq]
      have hne : (⟨j.1, by omega⟩ : Fin 4) ≠ ⟨3, by decide⟩ := fun h ↦ by
        have hval : j.1 = 3 := congrArg Fin.val h; exact absurd hval (by have := j.2; omega)
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hne⟩⟩
    · exact absurd k'.2 (by simp [jWeight])
    · simp only [Equiv.coe_fn_mk, efrGraph_adj, jGraph_adj, jBase_adj_row_grid, toFun, ne_eq]
      have hne : (⟨3, by decide⟩ : Fin 4) ≠ ⟨j'.1, by omega⟩ := fun h ↦ by
        have hval : 3 = j'.1 := congrArg Fin.val h; exact absurd hval (by have := j'.2; omega)
      exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hne⟩⟩
    · simp [efrGraph_adj, jGraph_adj, toFun]
    · exact absurd k'.2 (by simp [jWeight])
    · exact absurd k.2 (by simp [jWeight])
    · exact absurd k.2 (by simp [jWeight])
    · exact absurd k.2 (by simp [jWeight])

/-- Transposing the `3 × 3` grid and swapping the row and column auxiliary vertices yields a graph
isomorphism `jGraph a b ≃g jGraph b a`. -/
theorem jGraph_iso_comm (a b : ℕ) :
    Nonempty (jGraph a b ≃g jGraph b a) := by
  let swapBase : ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) → ((Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3))
    | .inl (i, j) => .inl (j, i)
    | .inr (.inl k) => .inr (.inr k)
    | .inr (.inr l) => .inr (.inl l)
  have hw : ∀ v, jWeight a b v = jWeight b a (swapBase v) := by
    rintro (⟨i, j⟩ | (k | l)) <;> simp [jWeight, swapBase, add_comm]
  let toFun : ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) →
      ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight b a v)) :=
    fun ⟨v, k⟩ ↦ ⟨swapBase v, Fin.cast (hw v) k⟩
  let invFun : ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight b a v)) →
      ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) :=
    fun ⟨v, k⟩ ↦ ⟨swapBase v, Fin.cast (by
      rcases v with ⟨i, j⟩ | (k | l) <;> simp [jWeight, swapBase, add_comm]) k⟩
  refine ⟨⟨⟨toFun, invFun, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨(⟨i, j⟩ | (k | l)), x⟩ <;> simp [toFun, invFun, swapBase]
  · rintro ⟨(⟨i, j⟩ | (k | l)), x⟩ <;> simp [toFun, invFun, swapBase]
  · rintro ⟨(⟨i, j⟩ | (k | l)), x⟩ ⟨(⟨i', j'⟩ | (k' | l')), y⟩ <;>
      simp [toFun, swapBase, and_comm]

private def twinClassSize {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : ℕ :=
  #(Finset.univ.filter fun y : V ↦ ∀ z : V, G.Adj y z ↔ G.Adj x z)

private lemma twinClassSize_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (x : V) :
    twinClassSize H (e x) = twinClassSize G x := by
  dsimp only [twinClassSize]
  refine Finset.card_bij (fun y _ ↦ e.symm y) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro y hy
    have hy' : ∀ z : W, H.Adj y z ↔ H.Adj (e x) z := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, fun z ↦ ?_⟩
    have h1 := hy' (e z)
    have h2 : H.Adj (e (e.symm y)) (e z) ↔ G.Adj (e.symm y) z := e.map_rel_iff
    rw [e.apply_symm_apply] at h2
    have h3 : H.Adj (e x) (e z) ↔ G.Adj x z := e.map_rel_iff
    exact h2.symm.trans (h1.trans h3)
  · intro y hy
    have hy' : ∀ z : V, G.Adj y z ↔ G.Adj x z := (mem_filter.mp hy).2
    refine ⟨e y, mem_filter.mpr ⟨mem_univ _, fun z ↦ ?_⟩, e.symm_apply_apply y⟩
    have h1 := hy' (e.symm z)
    have h2 : H.Adj (e y) (e (e.symm z)) ↔ G.Adj y (e.symm z) := e.map_rel_iff
    have h3 : H.Adj (e x) (e (e.symm z)) ↔ G.Adj x (e.symm z) := e.map_rel_iff
    rw [e.apply_symm_apply] at h2 h3
    exact h2.trans (h1.trans h3.symm)

private lemma twinClassSize_jGraph {a b : ℕ} (hab : 1 ≤ a + b)
    (x : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v)) :
    twinClassSize (jGraph a b) x = jWeight a b x.1 := by
  have hsep_tf : ∀ u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3), u ≠ v →
      0 < jWeight 1 0 u → 0 < jWeight 1 0 v →
      #(Finset.univ.filter fun z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ↦
        0 < jWeight 1 0 z ∧ ¬ (jBase.Adj u z ↔ jBase.Adj v z)) > 0 := by decide
  have hsep_ft : ∀ u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3), u ≠ v →
      0 < jWeight 0 1 u → 0 < jWeight 0 1 v →
      #(Finset.univ.filter fun z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ↦
        0 < jWeight 0 1 z ∧ ¬ (jBase.Adj u z ↔ jBase.Adj v z)) > 0 := by decide
  have hsep_tt : ∀ u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3), u ≠ v →
      0 < jWeight 1 1 u → 0 < jWeight 1 1 v →
      #(Finset.univ.filter fun z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ↦
        0 < jWeight 1 1 z ∧ ¬ (jBase.Adj u z ↔ jBase.Adj v z)) > 0 := by decide
  have hsep : ∀ (ba bb : Bool) (u v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)), u ≠ v →
      (if ba then 1 else 0) + (if bb then 1 else 0) > 0 →
      0 < jWeight (if ba then 1 else 0) (if bb then 1 else 0) u →
      0 < jWeight (if ba then 1 else 0) (if bb then 1 else 0) v →
      #(Finset.univ.filter fun z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3) ↦
        0 < jWeight (if ba then 1 else 0) (if bb then 1 else 0) z ∧
          ¬ (jBase.Adj u z ↔ jBase.Adj v z)) > 0 := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ u v hne hpos hu hv
    · simp at hpos
    · exact hsep_ft u v hne hu hv
    · exact hsep_tf u v hne hu hv
    · exact hsep_tt u v hne hu hv
  have hw_pos_iff : ∀ z : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3),
      0 < jWeight a b z ↔
        0 < jWeight (if 0 < a then 1 else 0) (if 0 < b then 1 else 0) z := by
    rintro (⟨i, j⟩ | (k | l)) <;> simp only [jWeight]
    · by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb]
    · by_cases ha : 0 < a <;> simp [ha]
    · by_cases hb : 0 < b <;> simp [hb]
  have hflt : (Finset.univ.filter fun y :
      (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight a b v) ↦
        ∀ z, (jGraph a b).Adj y z ↔ (jGraph a b).Adj x z) =
      (Finset.univ : Finset (Fin (jWeight a b x.1))).map
        ⟨fun i ↦ ⟨x.1, i⟩, fun _ _ h ↦ by simpa using h⟩ := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_map]
    refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; exact fun _ ↦ Iff.rfl⟩
    have hyx : y.1 = x.1 := by
      by_contra hne
      have hba : (if decide (0 < a) then 1 else 0) + (if decide (0 < b) then 1 else 0) > 0 := by
        by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb]; omega
      have hcard_pos := hsep (decide (0 < a)) (decide (0 < b)) y.1 x.1 hne hba
        (by simpa [decide_eq_true_eq] using (hw_pos_iff y.1).mp (Fin.pos y.2))
        (by simpa [decide_eq_true_eq] using (hw_pos_iff x.1).mp (Fin.pos x.2))
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_pos
      obtain ⟨hz_pos, hzn⟩ := (mem_filter.mp hz).2
      have hz_ab : 0 < jWeight a b z :=
        (hw_pos_iff z).mpr (by simpa [decide_eq_true_eq] using hz_pos)
      exact hzn (hy ⟨z, ⟨0, hz_ab⟩⟩)
    cases y with
    | mk yv yi => dsimp only at hyx; subst hyx; exact ⟨yi, rfl⟩
  rw [twinClassSize, hflt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For `b₁ ≤ a₁`, `b₂ ≤ a₂`, `a₁ + b₁ = a₂ + b₂ ≥ 1`, and `b₁ ≠ b₂`, the graphs `jGraph a₁ b₁`
and `jGraph a₂ b₂` are non-isomorphic. -/
theorem not_iso_jGraph {a₁ b₁ a₂ b₂ : ℕ} (hw : 1 ≤ a₁ + b₁) (hsum : a₁ + b₁ = a₂ + b₂)
    (h1 : b₁ ≤ a₁) (h2 : b₂ ≤ a₂) (hne : b₁ ≠ b₂) :
    ¬ Nonempty (jGraph a₁ b₁ ≃g jGraph a₂ b₂) := by
  have haux : ∀ {c₁ d₁ c₂ d₂ : ℕ}, 1 ≤ c₁ + d₁ → c₁ + d₁ = c₂ + d₂ → d₁ ≤ c₁ → d₂ ≤ c₂ →
      d₁ < d₂ → ¬ Nonempty (jGraph c₁ d₁ ≃g jGraph c₂ d₂) := by
    intro c₁ d₁ c₂ d₂ hw' hsum' h1' h2' hlt ⟨e⟩
    have hd₂_pos : 0 < d₂ := by omega
    let y : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight c₂ d₂ v) :=
      ⟨.inr (.inr 0), ⟨0, hd₂_pos⟩⟩
    have htw_y : twinClassSize (jGraph c₂ d₂) y = d₂ := twinClassSize_jGraph (by omega) y
    have htw_x : twinClassSize (jGraph c₁ d₁) (e.symm y) = d₂ := by
      have h1 := twinClassSize_iso e (e.symm y)
      rw [e.apply_symm_apply] at h1
      exact h1.symm.trans htw_y
    rw [twinClassSize_jGraph hw'] at htw_x
    rcases hx : (e.symm y).1 with ⟨i, j⟩ | (k | l)
    · rw [hx] at htw_x; simp only [jWeight] at htw_x; omega
    · rw [hx] at htw_x; simp only [jWeight] at htw_x
      by_cases hd₁0 : d₁ = 0
      · omega
      · have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero hd₁0
        let x₀ : (v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight c₁ d₁ v) :=
          ⟨.inr (.inr 0), ⟨0, hd₁_pos⟩⟩
        have htw_x0 : twinClassSize (jGraph c₂ d₂) (e x₀) = d₁ :=
          (twinClassSize_iso e x₀).trans (twinClassSize_jGraph hw' x₀)
        rw [twinClassSize_jGraph (by omega)] at htw_x0
        rcases hy0 : (e x₀).1 with ⟨i', j'⟩ | (k' | l') <;>
          (rw [hy0] at htw_x0; simp only [jWeight] at htw_x0; omega)
    · rw [hx] at htw_x; simp only [jWeight] at htw_x; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux hw hsum h1 h2 hlt
  · exact fun ⟨e⟩ ↦ haux (by omega) hsum.symm h2 h1 hgt ⟨e.symm⟩

end JFamily

/-! ### 6. Linearly Many Tight Graphs and Small Orders -/

section ManyTight

private def transportGraph {V : Type*} (G : SimpleGraph V) (n : ℕ) (e : V ≃ Fin n) :
    SimpleGraph (Fin n) :=
  SimpleGraph.comap e.symm G

private lemma transportGraph_iso {V : Type*} (G : SimpleGraph V) (n : ℕ) (e : V ≃ Fin n) :
    Nonempty (G ≃g transportGraph G n e) :=
  ⟨⟨e, fun {u v} ↦ by simp [transportGraph]⟩⟩

private lemma map_isNClique_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {K : Finset V} {m : ℕ} (hK : G.IsNClique m K) :
    H.IsNClique m (K.map e.toEquiv.toEmbedding) := by
  refine ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hK.card_eq]⟩
  simp only [coe_map, Equiv.coe_toEmbedding, Set.mem_image, mem_coe] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx; obtain ⟨v, hv, rfl⟩ := hy
  exact e.map_rel_iff.mpr (hK.isClique hu hv fun h ↦ hxy (congrArg e h))

private lemma card_cliqueFinset_three_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (e : G ≃g H) :
    #(G.cliqueFinset 3) = #(H.cliqueFinset 3) := by
  refine Finset.card_bij (fun K _ ↦ K.map e.toEquiv.toEmbedding)
    (fun K hK ↦ mem_cliqueFinset_iff.mpr (map_isNClique_of_iso e (mem_cliqueFinset_iff.mp hK)))
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEquiv.toEmbedding h) ?_
  intro K hK
  refine ⟨K.map e.symm.toEquiv.toEmbedding,
    mem_cliqueFinset_iff.mpr (map_isNClique_of_iso e.symm (mem_cliqueFinset_iff.mp hK)), ?_⟩
  ext x; simp only [mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hy hx; simpa using hz,
    fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩

/-- For every positive multiple `n` of `6`, there exists a tight graph on `Fin n`. -/
theorem exists_tight_of_six_dvd {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, IsTight G := by
  classical
  obtain ⟨k, hk⟩ := h6
  have hk_pos : 1 ≤ k := by omega
  have hcard : Fintype.card ((v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then k else k)) = n := by
    rw [card_prismBlowUp]; omega
  let e := Fintype.equivFinOfCardEq hcard
  obtain ⟨iso⟩ := transportGraph_iso (prismBlowUp k k) n e
  exact ⟨transportGraph (prismBlowUp k k) n e, inferInstance,
    (Iso.isTight_iff iso).mp (isTight_prismBlowUp_self hk_pos)⟩

/-- **Linearly many tight graphs**: for every positive multiple `n` of `12`,
there exist `⌊n / 24⌋ + 3 ≥ n / 24 + 2` pairwise non-isomorphic tight graphs on `Fin n`. -/
theorem many_tight_graphs {n : ℕ} (hn : 0 < n) (h12 : 12 ∣ n) :
    ∃ f : Fin (n / 24 + 3) → SimpleGraph (Fin n),
      (∀ i, ∃ _ : DecidableRel (f i).Adj, IsTight (f i)) ∧
      ∀ i j, i ≠ j → ¬ Nonempty (f i ≃g f j) := by
  classical
  obtain ⟨w, hw_eq⟩ := h12
  have hw_pos : 1 ≤ w := by omega
  have hcard_prism :
      Fintype.card ((v : Fin 2 × Fin 3) × Fin (if v.1 = 0 then 2 * w else 2 * w)) = n := by
    rw [card_prismBlowUp]; omega
  have hcard_icosa : Fintype.card (Fin 12 × Fin w) = n := by simp [Fintype.card_prod]; omega
  let ePrism := Fintype.equivFinOfCardEq hcard_prism
  let eIcosa := Fintype.equivFinOfCardEq hcard_icosa
  let gPrism : SimpleGraph (Fin n) := transportGraph (prismBlowUp (2 * w) (2 * w)) n ePrism
  let gIcosa : SimpleGraph (Fin n) := transportGraph (icosaComplementBlowUp w) n eIcosa
  have hcardJ : ∀ b : ℕ, b ≤ w →
      Fintype.card ((v : (Fin 3 × Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) × Fin (jWeight (w - b) b v)) = n :=
    fun b hb ↦ by rw [card_jGraph]; omega
  let gJ : (b : ℕ) → b ≤ w → SimpleGraph (Fin n) := fun b hb ↦
    transportGraph (jGraph (w - b) b) n (Fintype.equivFinOfCardEq (hcardJ b hb))
  have hb_le : ∀ i : Fin (n / 24 + 3), 2 * (i.1 - 2) ≤ w := fun i ↦ by have := i.2; omega
  let f : Fin (n / 24 + 3) → SimpleGraph (Fin n) := fun i ↦
    match h : i.1 with
    | 0 => gPrism
    | 1 => gIcosa
    | b + 2 => gJ b (by have := hb_le i; omega)
  have htri_prism : #(gPrism.cliqueFinset 3) = 16 * w ^ 3 := by
    obtain ⟨iso⟩ := transportGraph_iso (prismBlowUp (2 * w) (2 * w)) n ePrism
    rw [← card_cliqueFinset_three_iso iso, card_cliqueFinset_three_prismBlowUp_two_mul]
  have htri_icosa : #(gIcosa.cliqueFinset 3) = 20 * w ^ 3 := by
    obtain ⟨iso⟩ := transportGraph_iso (icosaComplementBlowUp w) n eIcosa
    rw [← card_cliqueFinset_three_iso iso, card_cliqueFinset_three_icosaComplementBlowUp]
  have htri_J : ∀ (b : ℕ) (hb : b ≤ w), #((gJ b hb).cliqueFinset 3) = 24 * w ^ 3 := fun b hb ↦ by
    obtain ⟨iso⟩ := transportGraph_iso (jGraph (w - b) b) n (Fintype.equivFinOfCardEq (hcardJ b hb))
    rw [← card_cliqueFinset_three_iso iso, card_cliqueFinset_three_jGraph, Nat.sub_add_cancel hb]
  refine ⟨f, fun i ↦ ?_, fun i j hij ⟨e⟩ ↦ ?_⟩
  · rcases i with ⟨iv, hi_lt⟩
    rcases iv with _ | _ | b
    · dsimp only [f]
      obtain ⟨iso⟩ := transportGraph_iso (prismBlowUp (2 * w) (2 * w)) n ePrism
      exact ⟨inferInstance, (Iso.isTight_iff iso).mp (isTight_prismBlowUp_self (by omega))⟩
    · dsimp only [f]
      obtain ⟨iso⟩ := transportGraph_iso (icosaComplementBlowUp w) n eIcosa
      exact ⟨inferInstance, (Iso.isTight_iff iso).mp (isTight_icosaComplementBlowUp hw_pos)⟩
    · dsimp only [f]
      have hb : b ≤ w := by omega
      obtain ⟨iso⟩ := transportGraph_iso (jGraph (w - b) b) n
        (Fintype.equivFinOfCardEq (hcardJ b hb))
      exact ⟨inferInstance, (Iso.isTight_iff iso).mp (isTight_jGraph (by omega))⟩
  · have htri_eq := card_cliqueFinset_three_iso e
    have hw3_pos : 0 < w ^ 3 := Nat.pow_pos hw_pos
    rcases i with ⟨iv, hi_lt⟩
    rcases j with ⟨jv, hj_lt⟩
    rcases iv with _ | _ | bi <;> rcases jv with _ | _ | bj
    · exact hij rfl
    · dsimp only [f] at htri_eq; rw [htri_prism, htri_icosa] at htri_eq; omega
    · dsimp only [f] at htri_eq; rw [htri_prism, htri_J bj (by omega)] at htri_eq; omega
    · dsimp only [f] at htri_eq; rw [htri_icosa, htri_prism] at htri_eq; omega
    · exact hij rfl
    · dsimp only [f] at htri_eq; rw [htri_icosa, htri_J bj (by omega)] at htri_eq; omega
    · dsimp only [f] at htri_eq; rw [htri_J bi (by omega), htri_prism] at htri_eq; omega
    · dsimp only [f] at htri_eq; rw [htri_J bi (by omega), htri_icosa] at htri_eq; omega
    · dsimp only [f] at e
      have hbi_ne : bi ≠ bj := fun h ↦ hij (by subst h; rfl)
      obtain ⟨isoi⟩ := transportGraph_iso (jGraph (w - bi) bi) n
        (Fintype.equivFinOfCardEq (hcardJ bi (by omega)))
      obtain ⟨isoj⟩ := transportGraph_iso (jGraph (w - bj) bj) n
        (Fintype.equivFinOfCardEq (hcardJ bj (by omega)))
      exact not_iso_jGraph (a₁ := w - bi) (b₁ := bi) (a₂ := w - bj) (b₂ := bj)
        (by omega) (by omega) (by omega) (by omega) hbi_ne
        ⟨isoi.trans (e.trans isoj.symm)⟩

/-- Explicit tightness witnesses for the small orders `n ∈ {6, 12, 18, 24, 30, 36, 42}`. -/
theorem tight_small_orders_witnesses :
    IsTight (prismBlowUp 1 1) ∧
      IsTight (prismBlowUp 2 2) ∧ IsTight icosaComplement ∧ IsTight (jGraph 1 0) ∧
      IsTight (prismBlowUp 3 3) ∧
      IsTight (prismBlowUp 4 4) ∧ IsTight (icosaComplementBlowUp 2) ∧
        IsTight (jGraph 2 0) ∧ IsTight (jGraph 1 1) ∧
      IsTight (prismBlowUp 5 5) ∧
      IsTight (prismBlowUp 6 6) ∧ IsTight (icosaComplementBlowUp 3) ∧
        IsTight (jGraph 3 0) ∧ IsTight (jGraph 2 1) ∧
      IsTight (prismBlowUp 7 7) :=
  ⟨isTight_prismBlowUp_self (by decide),
    isTight_prismBlowUp_self (by decide), isTight_icosaComplement, isTight_jGraph (by decide),
    isTight_prismBlowUp_self (by decide),
    isTight_prismBlowUp_self (by decide), isTight_icosaComplementBlowUp (by decide),
      isTight_jGraph (by decide), isTight_jGraph (by decide),
    isTight_prismBlowUp_self (by decide),
    isTight_prismBlowUp_self (by decide), isTight_icosaComplementBlowUp (by decide),
      isTight_jGraph (by decide), isTight_jGraph (by decide),
    isTight_prismBlowUp_self (by decide)⟩

end ManyTight

end SimpleGraph.SpectralBook
