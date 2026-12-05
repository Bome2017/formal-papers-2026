module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Shib Sankar Saha,
   "Characterizing uniform hypergraphs via Seidel matrix and Seidel energy", arXiv:2606.17817 (v1),
   https://arxiv.org/abs/2606.17817v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_17817/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import Papers.arxiv_2606_17817.EquitablePartition

import PaperLib.Combinatorics.WeightedSpectrum.Multipartite

/-!
# The Uniform Hypertriangle, Failure of Haemers' Conjecture, and Seidel Hyperenergeticity

This module formalizes Section 4 part 2 (`DM.tex` lines 653–970) and Section 6 (`DM.tex`
lines 1390–1420) of *Characterizing uniform hypergraphs via Seidel matrix and Seidel energy* by
Alexander Guterman and Shib Sankar Saha (`arXiv:2606.17817v1`) under standard Lean axioms.

## Main declarations

- **Hypertriangle**: `hypertriangleEdge1`, `hypertriangleEdge2`, `hypertriangleEdge3`,
  `hypertriangle`, `card_edges_hypertriangle`, `isLinearUniform_hypertriangle`,
  `isSimpleHypergraph_hypertriangle`, `isConnected_hypertriangle`.
- **Spectrum, energy, and Haemers' conjecture ($k \ge 3$)**:
  `seidelMatrix_hypertriangle_mulVec_sub_single`, `hypertrianglePart`,
  `hypertriangleQuotientEntry`, `hypertriangleSeidelQuotient`,
  `surjective_hypertrianglePart`, `isSeidelEquitable_hypertriangle`,
  `seidelQuotientMatrix_hypertriangle`, `roots_hypertriangleSeidelQuotient_le_seidelSpec`,
  `charpoly_hypertriangleSeidelQuotient`, `charpoly_seidelMatrix_hypertriangle`,
  `seidelSpec_hypertriangle`, `seidelEnergy_hypertriangle`, `hypertriangle_two_eq_complete`,
  `seidelSpec_hypertriangle_two`, `seidelEnergy_hypertriangle_two`,
  `seidelEnergy_hypertriangle_two_ne_formula`, `seidelEnergy_hypertriangle_lt_complete`,
  `exists_seidelEnergy_lt_complete`, `not_hasCompleteMinSeidelEnergy`.
- **Hyperenergeticity**: `not_isHyperenergetic_top`, `exists_isHyperenergetic_fin_twelve`,
  `IsSeidelHyperenergetic`, `IsSeidelNonHyperenergetic`, `isSeidelNonHyperenergetic_hypertriangle`,
  `exists_isSeidelHyperenergetic_two_fin_four`.

## Source correspondence

- Definition 4.10, Lemma 4.11, Theorem 4.12 & Theorem 4.13
  (`\label{thm:haemers-fails}`, `DM.tex` lines 653–968): `hypertriangle` through
  `not_hasCompleteMinSeidelEnergy`.
- Section 6 (`DM.tex` lines 1390–1420): `SimpleGraph.IsHyperenergetic`, `not_isHyperenergetic_top`,
  `exists_isHyperenergetic_fin_twelve`, `IsSeidelHyperenergetic`, `IsSeidelNonHyperenergetic`,
  `isSeidelNonHyperenergetic_hypertriangle`.

## Formalization Notes

- **Lemma 4.11 (`\label{LHY3}`, `arXiv:2606.17817v1`, `DM.tex` lines 660–665) and Theorem 4.12
  (`\label{HY3}`, lines 766–770)**: $\mathcal{T}_3^k$ is defined for $k \ge 2$, while $k \ge 3$ is
  stated explicitly only in Theorem 4.13 (line 779). At $k = 2$, $\mathcal{T}_3^2 = \mathcal{C}_3^2$
  (`hypertriangle_two_eq_complete`) has Seidel spectrum $\{1, 1, -2\}$
  (`seidelSpec_hypertriangle_two`) and Seidel energy $4$ (`seidelEnergy_hypertriangle_two`),
  whereas $(3k - 9) + 4\sqrt{k^2 - 4} + \sqrt{k^2 + 6k - 7}$ evaluates at $k = 2$ to $0 \ne 4$
  (`seidelEnergy_hypertriangle_two_ne_formula`). Both formulas hold for all $k \ge 3$.
-/

public section

namespace Papers.arxiv_2606_17817

open Finset TauCeti
open scoped Matrix Polynomial Hypergraph

/-! ### 1. Construction and Difference Eigenvectors of the $k$-Uniform Hypertriangle -/

section HypertriangleConstruction

/-- First hyperedge $e_1 = \{v_1, \dots, v_k\}$ of `hypertriangle k`. -/
def hypertriangleEdge1 (k : ℕ) (_hk : 2 ≤ k) : Finset (Fin (3 * k - 3)) :=
  Finset.univ.filter fun v ↦ v.val < k
theorem hypertriangleEdge1_def (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge1 k hk = Finset.univ.filter fun v ↦ v.val < k := by rfl
@[simp, grind =] theorem mem_hypertriangleEdge1 {k : ℕ} {hk : 2 ≤ k} {v : Fin (3 * k - 3)} :
    v ∈ hypertriangleEdge1 k hk ↔ v.val < k := by simp [hypertriangleEdge1_def]
/-- Second hyperedge $e_2 = \{v_k, \dots, v_{2k-1}\}$ of `hypertriangle k`. -/
def hypertriangleEdge2 (k : ℕ) (_hk : 2 ≤ k) : Finset (Fin (3 * k - 3)) :=
  Finset.univ.filter fun v ↦ k - 1 ≤ v.val ∧ v.val < 2 * k - 1
theorem hypertriangleEdge2_def (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge2 k hk = Finset.univ.filter fun v ↦ k - 1 ≤ v.val ∧ v.val < 2 * k - 1 := by
  rfl
@[simp, grind =] theorem mem_hypertriangleEdge2 {k : ℕ} {hk : 2 ≤ k} {v : Fin (3 * k - 3)} :
    v ∈ hypertriangleEdge2 k hk ↔ k - 1 ≤ v.val ∧ v.val < 2 * k - 1 := by
  simp [hypertriangleEdge2_def]
/-- Third hyperedge $e_3 = \{v_{2k-1}, \dots, v_{3k-3}, v_1\}$ of `hypertriangle k`. -/
def hypertriangleEdge3 (k : ℕ) (_hk : 2 ≤ k) : Finset (Fin (3 * k - 3)) :=
  Finset.univ.filter fun v ↦ 2 * k - 2 ≤ v.val ∨ v.val = 0
theorem hypertriangleEdge3_def (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge3 k hk = Finset.univ.filter fun v ↦ 2 * k - 2 ≤ v.val ∨ v.val = 0 := by rfl
@[simp, grind =] theorem mem_hypertriangleEdge3 {k : ℕ} {hk : 2 ≤ k} {v : Fin (3 * k - 3)} :
    v ∈ hypertriangleEdge3 k hk ↔ 2 * k - 2 ≤ v.val ∨ v.val = 0 := by simp [hypertriangleEdge3_def]

@[simp] theorem card_hypertriangleEdge1 (k : ℕ) (hk : 2 ≤ k) : #(hypertriangleEdge1 k hk) = k := by
  have heq : hypertriangleEdge1 k hk = (univ : Finset (Fin k)).image
      (fun i : Fin k ↦ (⟨i.val, by omega⟩ : Fin (3 * k - 3))) := by
    ext v; simp only [mem_hypertriangleEdge1, mem_image, mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)), card_univ,
    Fintype.card_fin]
@[simp] theorem card_hypertriangleEdge2 (k : ℕ) (hk : 2 ≤ k) : #(hypertriangleEdge2 k hk) = k := by
  have heq : hypertriangleEdge2 k hk = (univ : Finset (Fin k)).image
      (fun i : Fin k ↦ (⟨(k - 1) + i.val, by omega⟩ : Fin (3 * k - 3))) := by
    ext v; simp only [mem_hypertriangleEdge2, mem_image, mem_univ, true_and]
    refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨v.val - (k - 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨i, hi⟩ ↦ ?_⟩
    have hv : v.val = (k - 1) + i.val := (congrArg Fin.val hi).symm; omega
  rw [heq, card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)),
    card_univ, Fintype.card_fin]
@[simp] theorem card_hypertriangleEdge3 (k : ℕ) (hk : 2 ≤ k) : #(hypertriangleEdge3 k hk) = k := by
  let f : Fin k → Fin (3 * k - 3) := fun i ↦
    if i.val = 0 then ⟨0, by omega⟩ else ⟨(2 * k - 3) + i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j h ↦ by
    have hv := congrArg Fin.val h; dsimp only [f] at hv
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp only [hi, hj, ↓reduceIte] at hv <;> exact Fin.ext (by omega)
  have heq : hypertriangleEdge3 k hk = (univ : Finset (Fin k)).image f := by
    ext v; simp only [mem_hypertriangleEdge3, mem_image, mem_univ, true_and, f]
    refine ⟨fun h ↦ h.elim (fun _ ↦ ⟨⟨v.val - (2 * k - 3), by omega⟩, ?_⟩)
      (fun h0 ↦ ⟨⟨0, by omega⟩, Fin.ext h0.symm⟩), fun ⟨i, hi⟩ ↦ ?_⟩
    · simp only [show v.val - (2 * k - 3) ≠ 0 by omega, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · by_cases hi0 : i.val = 0 <;> simp only [hi0, ↓reduceIte] at hi
      · exact Or.inr (congrArg Fin.val hi).symm
      · have hv : v.val = (2 * k - 3) + i.val := (congrArg Fin.val hi).symm
        exact Or.inl (by omega)
  rw [heq, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]

/-- The `k`-uniform *hypertriangle* $\mathcal{T}_3^k$ (`2 ≤ k`) on `Fin (3 * k - 3)`. -/
def hypertriangle (k : ℕ) (hk : 2 ≤ k) : UniformHypergraph k (Fin (3 * k - 3)) where
  edges := {hypertriangleEdge1 k hk, hypertriangleEdge2 k hk, hypertriangleEdge3 k hk}
  edge_card e he := by
    rcases by simpa using he with rfl | rfl | rfl
    exacts [card_hypertriangleEdge1 k hk, card_hypertriangleEdge2 k hk,
      card_hypertriangleEdge3 k hk]
theorem edges_hypertriangle (k : ℕ) (hk : 2 ≤ k) : (hypertriangle k hk).edges =
    {hypertriangleEdge1 k hk, hypertriangleEdge2 k hk, hypertriangleEdge3 k hk} := by rfl
@[simp, grind =] theorem mem_edges_hypertriangle {k : ℕ} {hk : 2 ≤ k}
    {e : Finset (Fin (3 * k - 3))} :
    e ∈ (hypertriangle k hk).edges ↔ e = hypertriangleEdge1 k hk ∨
      e = hypertriangleEdge2 k hk ∨ e = hypertriangleEdge3 k hk := by simp [edges_hypertriangle]

private lemma hypertriangleEdge1_inter_edge2 (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge1 k hk ∩ hypertriangleEdge2 k hk = {⟨k - 1, by omega⟩} := by
  ext v; simp only [mem_inter, mem_hypertriangleEdge1, mem_hypertriangleEdge2, mem_singleton,
    Fin.ext_iff]; omega
private lemma hypertriangleEdge2_inter_edge3 (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge2 k hk ∩ hypertriangleEdge3 k hk = {⟨2 * k - 2, by omega⟩} := by
  ext v; simp only [mem_inter, mem_hypertriangleEdge2, mem_hypertriangleEdge3, mem_singleton,
    Fin.ext_iff]; omega
private lemma hypertriangleEdge1_inter_edge3 (k : ℕ) (hk : 2 ≤ k) :
    hypertriangleEdge1 k hk ∩ hypertriangleEdge3 k hk = {⟨0, by omega⟩} := by
  ext v; simp only [mem_inter, mem_hypertriangleEdge1, mem_hypertriangleEdge3, mem_singleton,
    Fin.ext_iff]; omega

/-- For every `2 ≤ k`, `hypertriangle k hk` has `3` hyperedges. -/
theorem card_edges_hypertriangle (k : ℕ) (hk : 2 ≤ k) : #(hypertriangle k hk).edges = 3 := by
  have h12 : hypertriangleEdge1 k hk ≠ hypertriangleEdge2 k hk := fun h ↦ by
    have hc := congrArg card (hypertriangleEdge1_inter_edge2 k hk)
    rw [← h, inter_self, card_hypertriangleEdge1, card_singleton] at hc; omega
  have h23 : hypertriangleEdge2 k hk ≠ hypertriangleEdge3 k hk := fun h ↦ by
    have hc := congrArg card (hypertriangleEdge2_inter_edge3 k hk)
    rw [← h, inter_self, card_hypertriangleEdge2, card_singleton] at hc; omega
  have h13 : hypertriangleEdge1 k hk ≠ hypertriangleEdge3 k hk := fun h ↦ by
    have hc := congrArg card (hypertriangleEdge1_inter_edge3 k hk)
    rw [← h, inter_self, card_hypertriangleEdge1, card_singleton] at hc; omega
  rw [edges_hypertriangle, card_insert_of_notMem, card_pair h23]; simp [h12, h13]

/-- For every `2 ≤ k`, `hypertriangle k hk` is linear. -/
theorem isLinearUniform_hypertriangle (k : ℕ) (hk : 2 ≤ k) :
    IsLinearUniform (hypertriangle k hk) := by
  rw [isLinearUniform_iff_card_inter_le_one]; intro e₁ he₁ e₂ he₂ hne
  rcases mem_edges_hypertriangle.mp he₁ with rfl | rfl | rfl <;>
    rcases mem_edges_hypertriangle.mp he₂ with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | simp [hypertriangleEdge1_inter_edge2,
      hypertriangleEdge2_inter_edge3, hypertriangleEdge1_inter_edge3, Finset.inter_comm]

/-- For every `2 ≤ k`, `(hypertriangle k hk).toHypergraph` is simple. -/
theorem isSimpleHypergraph_hypertriangle (k : ℕ) (hk : 2 ≤ k) :
    IsSimpleHypergraph (hypertriangle k hk).toHypergraph :=
  isSimpleHypergraph_toHypergraph (hypertriangle k hk) hk

/-- For every `2 ≤ k`, `(hypertriangle k hk).toHypergraph` is connected. -/
theorem isConnected_hypertriangle (k : ℕ) (hk : 2 ≤ k) :
    (hypertriangle k hk).toHypergraph.IsConnected := by
  let H := (hypertriangle k hk).toHypergraph
  let v₀ : Fin (3 * k - 3) := ⟨0, by omega⟩; let v₁ : Fin (3 * k - 3) := ⟨k - 1, by omega⟩
  have he₁ : (hypertriangleEdge1 k hk : Set (Fin (3 * k - 3))) ∈ H.edgeSet := by
    rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet]; simp
  have he₂ : (hypertriangleEdge2 k hk : Set (Fin (3 * k - 3))) ∈ H.edgeSet := by
    rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet]; simp
  have he₃ : (hypertriangleEdge3 k hk : Set (Fin (3 * k - 3))) ∈ H.edgeSet := by
    rw [UniformHypergraph.coe_mem_toHypergraph_edgeSet]; simp
  have hv₀₁ := Hypergraph.VertReachable.of_mem_edgeSet he₁ (u := v₀) (v := v₁)
    (by simp [v₀]; omega) (by simp [v₁]; omega)
  have hreach₀ : ∀ u : Fin (3 * k - 3), H.VertReachable v₀ u := fun u ↦ by
    by_cases hu1 : u.val < k
    · exact Hypergraph.VertReachable.of_mem_edgeSet he₁ (by simp [v₀]; omega) (by simp [hu1])
    · by_cases hu2 : u.val < 2 * k - 1
      · exact hv₀₁.trans (Hypergraph.VertReachable.of_mem_edgeSet he₂ (by simp [v₁]; omega)
          (by simp; omega))
      · exact Hypergraph.VertReachable.of_mem_edgeSet he₃ (by simp [v₀]) (by simp; omega)
  rw [Hypergraph.isConnected_def]
  exact ⟨⟨v₀, by simp⟩, fun u _ w _ ↦ (hreach₀ u).symm.trans (hreach₀ w)⟩

private lemma codegree_hypertriangle_of_ne {k : ℕ} (hk : 2 ≤ k) {u v : Fin (3 * k - 3)}
    (huv : u ≠ v) : (hypertriangle k hk).codegree {u, v} =
      if (u ∈ hypertriangleEdge1 k hk ∧ v ∈ hypertriangleEdge1 k hk) ∨
         (u ∈ hypertriangleEdge2 k hk ∧ v ∈ hypertriangleEdge2 k hk) ∨
         (u ∈ hypertriangleEdge3 k hk ∧ v ∈ hypertriangleEdge3 k hk) then 1 else 0 := by
  have hle := (isLinearUniform_iff_codegree_le_one.mp (isLinearUniform_hypertriangle k hk)) u v huv
  split_ifs with hmem
  · apply le_antisymm hle; rw [UniformHypergraph.codegree_def, one_le_card]
    rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    exacts [
      ⟨hypertriangleEdge1 k hk, mem_filter.mpr ⟨by simp, insert_subset_iff.mpr ⟨hu, by simp [hv]⟩⟩⟩,
      ⟨hypertriangleEdge2 k hk, mem_filter.mpr ⟨by simp, insert_subset_iff.mpr ⟨hu, by simp [hv]⟩⟩⟩,
      ⟨hypertriangleEdge3 k hk, mem_filter.mpr ⟨by simp, insert_subset_iff.mpr ⟨hu, by simp [hv]⟩⟩⟩]
  · rw [UniformHypergraph.codegree_def, card_eq_zero, filter_eq_empty_iff]
    intro e he hsub; have hu : u ∈ e := hsub (by simp); have hv : v ∈ e := hsub (by simp)
    rcases mem_edges_hypertriangle.mp he with rfl | rfl | rfl <;> tauto

private lemma seidelMatrix_hypertriangle_apply_ne {k : ℕ} (hk : 2 ≤ k) {u v : Fin (3 * k - 3)}
    (huv : u ≠ v) : seidelMatrix (hypertriangle k hk) ℝ u v =
      if (u ∈ hypertriangleEdge1 k hk ∧ v ∈ hypertriangleEdge1 k hk) ∨
         (u ∈ hypertriangleEdge2 k hk ∧ v ∈ hypertriangleEdge2 k hk) ∨
         (u ∈ hypertriangleEdge3 k hk ∧ v ∈ hypertriangleEdge3 k hk) then -1 else 1 := by
  rw [seidelMatrix_apply_ne _ _ huv, codegree_hypertriangle_of_ne hk huv]; split_ifs <;> norm_num

/-- Distinct vertices `u ≠ v` sharing the exact same incident hyperedges in `hypertriangle k hk`
yield an eigenvalue-`1` difference eigenvector `Pi.single v 1 - Pi.single u 1`. -/
theorem seidelMatrix_hypertriangle_mulVec_sub_single {k : ℕ} (hk : 2 ≤ k)
    {u v : Fin (3 * k - 3)} (huv : u ≠ v)
    (he₁ : u ∈ hypertriangleEdge1 k hk ↔ v ∈ hypertriangleEdge1 k hk)
    (he₂ : u ∈ hypertriangleEdge2 k hk ↔ v ∈ hypertriangleEdge2 k hk)
    (he₃ : u ∈ hypertriangleEdge3 k hk ↔ v ∈ hypertriangleEdge3 k hk)
    (hcommon : u ∈ hypertriangleEdge1 k hk ∨ u ∈ hypertriangleEdge2 k hk ∨
      u ∈ hypertriangleEdge3 k hk) :
    seidelMatrix (hypertriangle k hk) ℝ *ᵥ (Pi.single v (1 : ℝ) - Pi.single u 1) =
      Pi.single v (1 : ℝ) - Pi.single u 1 := by
  have hshare : (u ∈ hypertriangleEdge1 k hk ∧ v ∈ hypertriangleEdge1 k hk) ∨
      (u ∈ hypertriangleEdge2 k hk ∧ v ∈ hypertriangleEdge2 k hk) ∨
      (u ∈ hypertriangleEdge3 k hk ∧ v ∈ hypertriangleEdge3 k hk) := by tauto
  have hshare' : (v ∈ hypertriangleEdge1 k hk ∧ u ∈ hypertriangleEdge1 k hk) ∨
      (v ∈ hypertriangleEdge2 k hk ∧ u ∈ hypertriangleEdge2 k hk) ∨
      (v ∈ hypertriangleEdge3 k hk ∧ u ∈ hypertriangleEdge3 k hk) := by tauto
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  ext w; simp only [Pi.sub_apply, Matrix.col_apply]; by_cases hwu : w = u
  · subst w; rw [seidelMatrix_hypertriangle_apply_ne hk huv, seidelMatrix_apply_self,
      Pi.single_eq_of_ne huv, Pi.single_eq_same]; simp only [hshare, ↓reduceIte]; ring
  · by_cases hwv : w = v
    · subst w; rw [seidelMatrix_apply_self, seidelMatrix_hypertriangle_apply_ne hk huv.symm,
        Pi.single_eq_same, Pi.single_eq_of_ne huv.symm]; simp only [hshare', ↓reduceIte]; ring
    · rw [seidelMatrix_hypertriangle_apply_ne hk hwv, seidelMatrix_hypertriangle_apply_ne hk hwu,
        Pi.single_eq_of_ne hwv, Pi.single_eq_of_ne hwu, sub_zero]
      exact sub_eq_zero.mpr (if_ctx_congr (or_congr
        (and_congr_right' (a := w ∈ hypertriangleEdge1 k hk) he₁.symm) (or_congr
          (and_congr_right' (a := w ∈ hypertriangleEdge2 k hk) he₂.symm)
          (and_congr_right' (a := w ∈ hypertriangleEdge3 k hk) he₃.symm)))
        (fun _ ↦ rfl) (fun _ ↦ rfl))

end HypertriangleConstruction

/-! ### 2. Seidel-Equitable Quotient, Spectrum, Energy, and Haemers' Conjecture -/

section HypertriangleSpectrumAndEnergy

/-- The `6`-cell vertex partition map `π : Fin (3 * k - 3) → Fin 6` of `hypertriangle k`. -/
def hypertrianglePart {k : ℕ} (_hk : 3 ≤ k) (v : Fin (3 * k - 3)) : Fin 6 :=
  if v.val = 0 then 0 else if v.val < k - 1 then 3 else if v.val = k - 1 then 1
  else if v.val < 2 * k - 2 then 4 else if v.val = 2 * k - 2 then 2 else 5
theorem hypertrianglePart_def {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    hypertrianglePart hk v = if v.val = 0 then 0 else if v.val < k - 1 then 3
      else if v.val = k - 1 then 1 else if v.val < 2 * k - 2 then 4
      else if v.val = 2 * k - 2 then 2 else 5 := by rfl
@[simp, grind =] theorem hypertrianglePart_apply {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    hypertrianglePart hk v = if v.val = 0 then 0 else if v.val < k - 1 then 3
      else if v.val = k - 1 then 1 else if v.val < 2 * k - 2 then 4
      else if v.val = 2 * k - 2 then 2 else 5 := by rfl

/-- Explicit `(i, j)` entry formula for `hypertriangleSeidelQuotient k`. -/
def hypertriangleQuotientEntry (k : ℕ) (i j : Fin 6) : ℝ :=
  match i.val, j.val with
  | 0, 0 => 0 | 0, 1 => -1 | 0, 2 => -1 | 0, 4 => (k : ℝ) - 2 | 0, _ => -((k : ℝ) - 2)
  | 1, 0 => -1 | 1, 1 => 0 | 1, 2 => -1 | 1, 5 => (k : ℝ) - 2 | 1, _ => -((k : ℝ) - 2)
  | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 0 | 2, 3 => (k : ℝ) - 2 | 2, _ => -((k : ℝ) - 2)
  | 3, 0 => -1 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => -((k : ℝ) - 3) | 3, _ => (k : ℝ) - 2
  | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 4 => -((k : ℝ) - 3) | 4, _ => (k : ℝ) - 2
  | _, 0 => -1 | _, 1 => 1 | _, 2 => -1 | _, 5 => -((k : ℝ) - 3) | _, _ => (k : ℝ) - 2
/-- Explicit `6 × 6` Seidel quotient matrix $Q^{\mathcal{S}}(\mathcal{T}_3^k)$. -/
def hypertriangleSeidelQuotient (k : ℕ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (hypertriangleQuotientEntry k)
theorem hypertriangleSeidelQuotient_def (k : ℕ) :
    hypertriangleSeidelQuotient k = Matrix.of (hypertriangleQuotientEntry k) := by rfl
@[simp, grind =] theorem hypertriangleSeidelQuotient_apply (k : ℕ) (i j : Fin 6) :
    hypertriangleSeidelQuotient k i j = hypertriangleQuotientEntry k i j := by rfl
private def hypertriangleCellSize (k : ℕ) (r : Fin 6) : ℕ := if r.val < 3 then 1 else k - 2
private lemma one_le_hypertriangleCellSize {k : ℕ} (hk : 3 ≤ k) (r : Fin 6) :
    1 ≤ hypertriangleCellSize k r := by dsimp only [hypertriangleCellSize]; split_ifs <;> omega
private def hypertriangleInterCellMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun r s ↦ match r.val, s.val with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 0
    | 0, 4 | 4, 0 | 1, 5 | 5, 1 | 2, 3 | 3, 2 | 3, 4 | 4, 3 | 3, 5 | 5, 3 | 4, 5 | 5, 4 => 1
    | _, _ => -1
private lemma forall_fin_six {P : Fin 6 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩)
    (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩) (h5 : P ⟨5, by decide⟩) : ∀ i : Fin 6, P i := by
  rintro ⟨_ | _ | _ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, h4, h5, by omega]

private def hypertriangleSigmaToFun {k : ℕ} (hk : 3 ≤ k) :
    (Σ r : Fin 6, Fin (hypertriangleCellSize k r)) → Fin (3 * k - 3)
  | ⟨⟨0, _⟩, _⟩ => ⟨0, by omega⟩ | ⟨⟨1, _⟩, _⟩ => ⟨k - 1, by omega⟩
  | ⟨⟨2, _⟩, _⟩ => ⟨2 * k - 2, by omega⟩
  | ⟨⟨3, _⟩, j⟩ => ⟨1 + j.val, by have := j.isLt; dsimp [hypertriangleCellSize] at this; omega⟩
  | ⟨⟨4, _⟩, j⟩ => ⟨k + j.val, by have := j.isLt; dsimp [hypertriangleCellSize] at this; omega⟩
  | ⟨⟨5, _⟩, j⟩ => ⟨2 * k - 1 + j.val, by
      have := j.isLt; dsimp [hypertriangleCellSize] at this; omega⟩
  | ⟨⟨_ + 6, hr⟩, _⟩ => absurd hr (by omega)

private def hypertriangleSigmaEquiv {k : ℕ} (hk : 3 ≤ k) :
    (Σ r : Fin 6, Fin (hypertriangleCellSize k r)) ≃ Fin (3 * k - 3) where
  toFun := hypertriangleSigmaToFun hk
  invFun v :=
    if h0 : v.val = 0 then ⟨0, ⟨0, by dsimp [hypertriangleCellSize]; omega⟩⟩
    else if h3 : v.val < k - 1 then ⟨3, ⟨v.val - 1, by dsimp [hypertriangleCellSize]; omega⟩⟩
    else if h1 : v.val = k - 1 then ⟨1, ⟨0, by dsimp [hypertriangleCellSize]; omega⟩⟩
    else if h4 : v.val < 2 * k - 2 then ⟨4, ⟨v.val - k, by dsimp [hypertriangleCellSize]; omega⟩⟩
    else if h2 : v.val = 2 * k - 2 then ⟨2, ⟨0, by dsimp [hypertriangleCellSize]; omega⟩⟩
    else ⟨5, ⟨v.val - (2 * k - 1), by have := v.isLt; dsimp [hypertriangleCellSize]; omega⟩⟩
  left_inv := by
    rintro ⟨⟨_ | _ | _ | _ | _ | _ | r, hr⟩, j⟩ <;>
      first | omega | · have hj := j.isLt; dsimp [hypertriangleCellSize] at hj
                        dsimp only [hypertriangleSigmaToFun]; split_ifs
                        all_goals first | omega | exact Sigma.ext rfl (heq_of_eq (Fin.ext
                          (by dsimp; omega)))
  right_inv v := by
    dsimp only; split_ifs <;> exact Fin.ext (by dsimp only [hypertriangleSigmaToFun]; omega)

private lemma fst_hypertriangleSigmaEquiv_symm {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    ((hypertriangleSigmaEquiv hk).symm v).1 = hypertrianglePart hk v := by
  rw [hypertrianglePart_apply]; dsimp only [hypertriangleSigmaEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> rfl

/-- For `3 ≤ k`, the `6`-cell partition map `hypertrianglePart hk` is surjective. -/
theorem surjective_hypertrianglePart {k : ℕ} (hk : 3 ≤ k) :
    Function.Surjective (hypertrianglePart hk) := fun r ↦
  ⟨hypertriangleSigmaEquiv hk ⟨r, ⟨0, one_le_hypertriangleCellSize hk r⟩⟩, by
    rw [← fst_hypertriangleSigmaEquiv_symm, Equiv.symm_apply_apply]⟩

private lemma mem_hypertriangleEdge1_iff_part {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    v ∈ hypertriangleEdge1 k (by omega) ↔
      hypertrianglePart hk v = 0 ∨ hypertrianglePart hk v = 1 ∨ hypertrianglePart hk v = 3 := by
  rw [mem_hypertriangleEdge1, hypertrianglePart_apply]; split_ifs <;> simp_all <;> omega
private lemma mem_hypertriangleEdge2_iff_part {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    v ∈ hypertriangleEdge2 k (by omega) ↔
      hypertrianglePart hk v = 1 ∨ hypertrianglePart hk v = 2 ∨ hypertrianglePart hk v = 4 := by
  rw [mem_hypertriangleEdge2, hypertrianglePart_apply]; split_ifs <;> simp_all <;> omega
private lemma mem_hypertriangleEdge3_iff_part {k : ℕ} (hk : 3 ≤ k) (v : Fin (3 * k - 3)) :
    v ∈ hypertriangleEdge3 k (by omega) ↔
      hypertrianglePart hk v = 0 ∨ hypertrianglePart hk v = 2 ∨ hypertrianglePart hk v = 5 := by
  rw [mem_hypertriangleEdge3, hypertrianglePart_apply]
  have := v.isLt; split_ifs <;> simp_all <;> omega

private lemma reindex_blockEquitable_eq_seidelMatrix_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    Matrix.reindex (hypertriangleSigmaEquiv hk) (hypertriangleSigmaEquiv hk)
        (Matrix.blockEquitableMatrix (hypertriangleCellSize k) (fun _ ↦ -1)
          hypertriangleInterCellMatrix) = seidelMatrix (hypertriangle k (by omega)) ℝ := by
  ext u v; by_cases huv : u = v
  · subst huv; simp
  · have huv' : (hypertriangleSigmaEquiv hk).symm u ≠ (hypertriangleSigmaEquiv hk).symm v :=
      fun h ↦ huv ((hypertriangleSigmaEquiv hk).symm.injective h)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockEquitableMatrix_apply,
      seidelMatrix_hypertriangle_apply_ne (by omega) huv]
    simp only [huv', ↓reduceIte, fst_hypertriangleSigmaEquiv_symm,
      mem_hypertriangleEdge1_iff_part hk, mem_hypertriangleEdge2_iff_part hk,
      mem_hypertriangleEdge3_iff_part hk]
    generalize hypertrianglePart hk u = r, hypertrianglePart hk v = s; revert r s
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · dsimp only [hypertriangleInterCellMatrix, Matrix.of_apply]; simp

private lemma blockEquitableQuotient_eq_hypertriangleSeidelQuotient {k : ℕ} (hk : 3 ≤ k) :
    Matrix.blockEquitableQuotient (hypertriangleCellSize k) (fun _ ↦ -1)
        hypertriangleInterCellMatrix = hypertriangleSeidelQuotient k := by
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hk3 : ((k - 2 - 1 : ℕ) : ℝ) = (k : ℝ) - 3 := by
    rw [show k - 2 - 1 = k - 3 by omega, Nat.cast_sub (by omega)]; norm_num
  ext r s; revert r s
  refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · rw [Matrix.blockEquitableQuotient_apply, hypertriangleSeidelQuotient_apply]
      dsimp only [hypertriangleCellSize, hypertriangleInterCellMatrix, Matrix.of_apply,
        hypertriangleQuotientEntry]
      simp [hk2, hk3]

/-- For `3 ≤ k`, `hypertrianglePart hk` is Seidel-equitable for `hypertriangle k`. -/
theorem isSeidelEquitable_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    IsSeidelEquitable (hypertriangle k (by omega)) (hypertrianglePart hk)
      (hypertriangleSeidelQuotient k) := by
  rw [isSeidelEquitable_iff, ← reindex_blockEquitable_eq_seidelMatrix_hypertriangle hk,
    ← blockEquitableQuotient_eq_hypertriangleSeidelQuotient hk]
  exact isEquitablePartition_reindex_blockEquitableMatrix (fun _ ↦ -1)
    hypertriangleInterCellMatrix (hypertriangleSigmaEquiv hk)
    (fst_hypertriangleSigmaEquiv_symm hk)
/-- Canonical Seidel quotient matrix of `hypertriangle k` under `hypertrianglePart hk`. -/
theorem seidelQuotientMatrix_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    seidelQuotientMatrix (hypertriangle k (by omega)) (hypertrianglePart hk) =
      hypertriangleSeidelQuotient k :=
  seidelQuotientMatrix_eq_of_isSeidelEquitable (surjective_hypertrianglePart hk)
    (isSeidelEquitable_hypertriangle hk)
/-- Spectrum containment `(hypertriangleSeidelQuotient k).charpoly.roots ≤ seidelSpec _`. -/
theorem roots_hypertriangleSeidelQuotient_le_seidelSpec {k : ℕ} (hk : 3 ≤ k) :
    (hypertriangleSeidelQuotient k).charpoly.roots ≤ seidelSpec (hypertriangle k (by omega)) :=
  roots_le_seidelSpec_of_isSeidelEquitable (surjective_hypertrianglePart hk)
    (isSeidelEquitable_hypertriangle hk)

private def finTwoProdThreeEquiv : Fin 2 × Fin 3 ≃ Fin 6 where
  toFun p := ⟨p.1.val + 2 * p.2.val, by omega⟩
  invFun v := (⟨v.val % 2, by omega⟩, ⟨v.val / 2, by omega⟩)
  left_inv := fun ⟨a, i⟩ ↦ by fin_cases a <;> fin_cases i <;> rfl
  right_inv := fun v ↦ by revert v; exact forall_fin_six rfl rfl rfl rfl rfl rfl
private def htQuot0Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 => 0 | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => -1
  | 0, 4 | 1, 5 | 2, 3 => -2 | 0, _ | 1, _ | 2, _ => 2 | 3, 3 | 4, 4 | 5, 5 => 3
  | 3, 2 | 4, 0 | 5, 1 => 1 | 3, 0 | 3, 1 | 4, 1 | 4, 2 | 5, 0 | 5, 2 => -1 | _, _ => -2
private def htQuot1Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 3 => -1 | 0, 4 => 1 | 0, 5 => -1 | 1, 3 => -1 | 1, 4 => -1 | 1, 5 => 1
  | 2, 3 => 1 | 2, 4 => -1 | 2, 5 => -1 | 3, 3 => -1 | 3, 4 => 1 | 3, 5 => 1
  | 4, 3 => 1 | 4, 4 => -1 | 4, 5 => 1 | 5, 3 => 1 | 5, 4 => 1 | 5, 5 => -1 | _, _ => 0
private def htBasisZ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 0 => 1 | 0, 2 => 1 | 0, _ => 0 | 1, 0 => 1 | 1, 2 => -1 | 1, 4 => 1 | 1, _ => 0
  | 2, 0 => 1 | 2, 4 => -1 | 2, _ => 0 | 3, 1 => 1 | 3, 5 => -1 | 3, _ => 0
  | 4, 1 => 1 | 4, 3 => 1 | 4, _ => 0 | _, 1 => 1 | _, 3 => -1 | _, 5 => 1 | _, _ => 0
private def htBasisInv3Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, _ => 0 | 1, 3 => 1 | 1, 4 => 1 | 1, 5 => 1 | 1, _ => 0
  | 2, 0 => 2 | 2, 1 => -1 | 2, 2 => -1 | 2, _ => 0 | 3, 3 => -1 | 3, 4 => 2 | 3, 5 => -1
  | 3, _ => 0 | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => -2 | 4, _ => 0 | _, 3 => -2 | _, 4 => 1
  | _, 5 => 1 | _, _ => 0
private def htDiag0Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 0 => -2 | 0, 1 => 2 | 0, _ => 0 | 1, 0 => -1 | 1, 1 => -1 | 1, _ => 0
  | 2, 2 => 1 | 2, 3 => -4 | 2, _ => 0 | 3, 2 => 2 | 3, 3 => 5 | 3, _ => 0
  | 4, 4 => 1 | 4, 5 => -4 | 4, _ => 0 | _, 4 => 2 | _, 5 => 5 | _, _ => 0
private def htDiag1Z : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j ↦ match i.val, j.val with
  | 0, 1 => -1 | 0, _ => 0 | 1, 1 => 1 | 1, _ => 0 | 2, 3 => 2 | 2, _ => 0
  | 3, 3 => -2 | 3, _ => 0 | 4, 5 => 2 | 4, _ => 0 | _, 5 => -2 | _, _ => 0

/-- Exact characteristic polynomial of `hypertriangleSeidelQuotient k`. -/
theorem charpoly_hypertriangleSeidelQuotient (k : ℕ) :
    (hypertriangleSeidelQuotient k).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C (2 * (k : ℝ) - 6) * Polynomial.X +
        Polynomial.C (13 - 6 * (k : ℝ))) ^ 2 *
      (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 3) * Polynomial.X -
        Polynomial.C (3 * (k : ℝ) - 4)) := by
  let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin 6)
  let D : Matrix (Fin 6) (Fin 6) ℝ := φ htDiag0Z + (k : ℝ) • φ htDiag1Z
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 else -((k : ℝ) - 2)) else (if j = 0 then -1 else (k : ℝ) - 1)
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 2 * ((k : ℝ) - 2))
    else (if j = 0 then 2 else -(2 * (k : ℝ) - 5))
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ if r = 0 then B₀ else B₁
  have hQ_eq : hypertriangleSeidelQuotient k = φ htQuot0Z + (k : ℝ) • φ htQuot1Z := by
    ext i j; revert i j
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [φ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, eq_intCast]
        dsimp [hypertriangleSeidelQuotient, hypertriangleQuotientEntry, htQuot0Z, htQuot1Z]
        push_cast; ring
  have hintertwine : hypertriangleSeidelQuotient k * φ htBasisZ = φ htBasisZ * D := by
    rw [hQ_eq]; dsimp only [D]
    rw [add_mul, Matrix.smul_mul, mul_add, Matrix.mul_smul, ← map_mul, ← map_mul,
      show htQuot0Z * htBasisZ = htBasisZ * htDiag0Z by decide,
      show htQuot1Z * htBasisZ = htBasisZ * htDiag1Z by decide, map_mul, map_mul]
  have hcp_eq : (hypertriangleSeidelQuotient k).charpoly = D.charpoly :=
    charpoly_eq_of_intBasis_intertwine htBasisZ htBasisInv3Z (m := 3) (by decide) (by decide)
      (by decide) hintertwine
  have hD_eq : D = Matrix.reindex finTwoProdThreeEquiv finTwoProdThreeEquiv
      (Matrix.blockDiagonal M) := by
    ext i j; revert i j
    refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin_six ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [D, φ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
          Matrix.map_apply, eq_intCast, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal_apply]
        dsimp [htDiag0Z, htDiag1Z, finTwoProdThreeEquiv, M, B₀, B₁]; push_cast; ring
  have htr0 : B₀.trace = (k : ℝ) - 3 := by rw [Matrix.trace_fin_two]; dsimp [B₀]; ring
  have hdet0 : B₀.det = -(3 * (k : ℝ) - 4) := by rw [Matrix.det_fin_two]; dsimp [B₀]; ring
  have hcp0 : B₀.charpoly = Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 3) * Polynomial.X -
      Polynomial.C (3 * (k : ℝ) - 4) := by rw [charpoly_fin_two_eq, htr0, hdet0, map_neg]; ring
  have htr1 : B₁.trace = -(2 * (k : ℝ) - 6) := by rw [Matrix.trace_fin_two]; dsimp [B₁]; ring
  have hdet1 : B₁.det = 13 - 6 * (k : ℝ) := by rw [Matrix.det_fin_two]; dsimp [B₁]; ring
  have hcp1 : B₁.charpoly = Polynomial.X ^ 2 + Polynomial.C (2 * (k : ℝ) - 6) * Polynomial.X +
      Polynomial.C (13 - 6 * (k : ℝ)) := by rw [charpoly_fin_two_eq, htr1, hdet1, map_neg]; ring
  rw [hcp_eq, hD_eq, Matrix.charpoly_reindex, charpoly_blockDiagonal_eq_prod, Fin.prod_univ_three]
  simp only [M, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    hcp0, hcp1]; ring

/-- For `3 ≤ k`, `(seidelMatrix (hypertriangle k _) ℝ).charpoly` factors via the quotient. -/
theorem charpoly_seidelMatrix_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    (seidelMatrix (hypertriangle k (by omega)) ℝ).charpoly =
      (Polynomial.X - 1) ^ (3 * k - 9) * (hypertriangleSeidelQuotient k).charpoly := by
  rw [← reindex_blockEquitable_eq_seidelMatrix_hypertriangle hk,
    charpoly_reindex_blockEquitableMatrix (one_le_hypertriangleCellSize hk),
    blockEquitableQuotient_eq_hypertriangleSeidelQuotient hk]
  congr 1; rw [Fin.prod_univ_six]
  simp only [hypertriangleCellSize, show (0 : Fin 6).val < 3 by decide,
    show (1 : Fin 6).val < 3 by decide, show (2 : Fin 6).val < 3 by decide,
    show ¬ (3 : Fin 6).val < 3 by decide, show ¬ (4 : Fin 6).val < 3 by decide,
    show ¬ (5 : Fin 6).val < 3 by decide, ↓reduceIte, Nat.sub_self, pow_zero, one_mul,
    map_neg, map_one, ← sub_eq_add_neg, ← pow_add]; congr 1; omega

/-- **Seidel spectrum of the `k`-uniform hypertriangle** for `3 ≤ k`. -/
theorem seidelSpec_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    seidelSpec (hypertriangle k (by omega)) = Multiset.replicate (3 * k - 9) 1 +
      {3 - (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 - 4), 3 - (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 - 4),
       3 - (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 - 4), 3 - (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 - 4),
       ((k : ℝ) - 3 + Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2,
       ((k : ℝ) - 3 - Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2} := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let r₁ := 3 - (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 - 4)
  let r₂ := 3 - (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 - 4)
  let s₁ := ((k : ℝ) - 3 + Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2
  let s₂ := ((k : ℝ) - 3 - Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2
  have hq₁ : Polynomial.X ^ 2 + Polynomial.C (2 * (k : ℝ) - 6) * Polynomial.X +
      Polynomial.C (13 - 6 * (k : ℝ)) =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [X_sq_add_C_mul_X_add_C_eq_mul (by nlinarith),
      show (2 * (k : ℝ) - 6) ^ 2 - 4 * (13 - 6 * (k : ℝ)) = 2 ^ 2 * ((k : ℝ) ^ 2 - 4) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      show (-(2 * (k : ℝ) - 6) + 2 * Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2 = r₁ by
        dsimp only [r₁]; ring,
      show (-(2 * (k : ℝ) - 6) - 2 * Real.sqrt ((k : ℝ) ^ 2 - 4)) / 2 = r₂ by
        dsimp only [r₂]; ring]
  have hq₂ : Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 3) * Polynomial.X -
      Polynomial.C (3 * (k : ℝ) - 4) =
      (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) := by
    rw [show Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 3) * Polynomial.X -
        Polynomial.C (3 * (k : ℝ) - 4) =
        Polynomial.X ^ 2 + Polynomial.C (-((k : ℝ) - 3)) * Polynomial.X +
          Polynomial.C (-(3 * (k : ℝ) - 4)) by simp only [map_neg]; ring,
      X_sq_add_C_mul_X_add_C_eq_mul (by nlinarith),
      show (-((k : ℝ) - 3)) ^ 2 - 4 * -(3 * (k : ℝ) - 4) =
        (k : ℝ) ^ 2 + 6 * (k : ℝ) - 7 by ring, neg_neg]
  have hp0 : ((Polynomial.X : ℝ[X]) - Polynomial.C 1) ^ (3 * k - 9) ≠ 0 :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero
  have hr₁₂ := mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have hs₁₂ := mul_ne_zero (Polynomial.X_sub_C_ne_zero s₁) (Polynomial.X_sub_C_ne_zero s₂)
  rw [seidelSpec_eq_charpoly_roots, charpoly_seidelMatrix_hypertriangle hk,
    charpoly_hypertriangleSeidelQuotient, hq₁, hq₂,
    show ((Polynomial.X : ℝ[X]) - 1) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_mul (mul_ne_zero hp0 (mul_ne_zero (pow_ne_zero 2 hr₁₂) hs₁₂)),
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 hr₁₂) hs₁₂), sq,
    Polynomial.roots_mul (mul_ne_zero hr₁₂ hr₁₂), Polynomial.roots_mul hr₁₂,
    Polynomial.roots_mul hs₁₂, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  congr 1

/-- **Seidel energy of the `k`-uniform hypertriangle** for `3 ≤ k`. -/
theorem seidelEnergy_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    seidelEnergy (hypertriangle k (by omega)) = (3 * (k : ℝ) - 9) +
      4 * Real.sqrt ((k : ℝ) ^ 2 - 4) + Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub1 : (k : ℝ) - 3 < Real.sqrt ((k : ℝ) ^ 2 - 4) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (k : ℝ) - 3)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hsub2 : (k : ℝ) - 3 < Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (k : ℝ) - 3)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
  have hcast : ((3 * k - 9 : ℕ) : ℝ) = 3 * (k : ℝ) - 9 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul]; norm_num
  rw [seidelEnergy_eq_sum_abs_seidelSpec, seidelSpec_hypertriangle hk, Multiset.map_add,
    Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, abs_one,
    mul_one, hcast]
  have hr₁ : 0 < 3 - (k : ℝ) + Real.sqrt ((k : ℝ) ^ 2 - 4) := by linarith
  have hr₂ : 3 - (k : ℝ) - Real.sqrt ((k : ℝ) ^ 2 - 4) < 0 := by linarith
  have hs₁ : 0 < ((k : ℝ) - 3 + Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2 := by linarith
  have hs₂ : ((k : ℝ) - 3 - Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7)) / 2 < 0 := by linarith
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, abs_of_pos hr₁, abs_of_neg hr₂, abs_of_pos hs₁, abs_of_neg hs₂]; ring

/-- **Boundary identification at `k = 2`**: `hypertriangle 2 _ = complete 2 (Fin 3)`. -/
theorem hypertriangle_two_eq_complete :
    hypertriangle 2 (by norm_num) = UniformHypergraph.complete 2 (Fin 3) := by
  apply UniformHypergraph.ext; ext e; rw [UniformHypergraph.mem_edges_complete]
  refine ⟨fun he ↦ (hypertriangle 2 (by norm_num)).edge_card e he, fun he ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
/-- **Boundary Seidel spectrum at `k = 2`**. -/
theorem seidelSpec_hypertriangle_two :
    seidelSpec (hypertriangle 2 (by norm_num)) = {1, 1, -2} := by
  rw [hypertriangle_two_eq_complete, seidelSpec_complete (by decide) (by norm_num)]
  norm_num [Fintype.card_fin]
/-- **Boundary Seidel energy at `k = 2`**. -/
theorem seidelEnergy_hypertriangle_two : seidelEnergy (hypertriangle 2 (by norm_num)) = 4 := by
  rw [hypertriangle_two_eq_complete, seidelEnergy_complete (by norm_num) (by decide)]
  norm_num [Fintype.card_fin]
/-- **Sharpness of `3 ≤ k` in the hypertriangle Seidel energy formula**. -/
theorem seidelEnergy_hypertriangle_two_ne_formula :
    seidelEnergy (hypertriangle 2 (by norm_num)) ≠ (3 * (2 : ℝ) - 9) +
      4 * Real.sqrt ((2 : ℝ) ^ 2 - 4) + Real.sqrt ((2 : ℝ) ^ 2 + 6 * (2 : ℝ) - 7) := by
  rw [seidelEnergy_hypertriangle_two, show (2 : ℝ) ^ 2 - 4 = 0 by norm_num,
    show (2 : ℝ) ^ 2 + 6 * (2 : ℝ) - 7 = 3 ^ 2 by norm_num, Real.sqrt_zero,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- **Strict Seidel energy inequality for `hypertriangle k`** (`3 ≤ k`). -/
theorem seidelEnergy_hypertriangle_lt_complete {k : ℕ} (hk : 3 ≤ k) :
    seidelEnergy (hypertriangle k (by omega)) <
      seidelEnergy (UniformHypergraph.complete k (Fin (3 * k - 3))) := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt1 : Real.sqrt ((k : ℝ) ^ 2 - 4) < (k : ℝ) := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ k)]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
  have hsqrt2 : Real.sqrt ((k : ℝ) ^ 2 + 6 * (k : ℝ) - 7) < (k : ℝ) + 3 := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (k : ℝ) + 3)]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have hcomp := six_mul_card_sub_one_le_seidelEnergy_complete
    (V := Fin (3 * k - 3)) hk (by rw [Fintype.card_fin])
  rw [Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_mul] at hcomp
  rw [seidelEnergy_hypertriangle hk]; norm_num at hcomp; linarith
/-- **Failure of Haemers' conjecture for `k`-uniform hypergraphs (`3 ≤ k`)**. -/
theorem exists_seidelEnergy_lt_complete {k : ℕ} (hk : 3 ≤ k) :
    ∃ H : UniformHypergraph k (Fin (3 * k - 3)),
      seidelEnergy H < seidelEnergy (UniformHypergraph.complete k (Fin (3 * k - 3))) :=
  ⟨hypertriangle k (by omega), seidelEnergy_hypertriangle_lt_complete hk⟩
/-- For every `3 ≤ k`, `¬ HasCompleteMinSeidelEnergy k (3 * k - 3)`. -/
theorem not_hasCompleteMinSeidelEnergy {k : ℕ} (hk : 3 ≤ k) :
    ¬ HasCompleteMinSeidelEnergy k (3 * k - 3) :=
  fun hmin ↦ (seidelEnergy_hypertriangle_lt_complete hk).not_ge
    (hasCompleteMinSeidelEnergy_iff.mp hmin (hypertriangle k (by omega)))

end HypertriangleSpectrumAndEnergy

/-! ### 3. Hyperenergetic Graphs and Seidel Hyperenergetic Uniform Hypergraphs -/

section Hyperenergetic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a nonempty finite vertex type `V`, `⊤` is not hyperenergetic. -/
theorem not_isHyperenergetic_top [Nonempty V] :
    ¬ (⊤ : SimpleGraph V).IsHyperenergetic :=
  SimpleGraph.isBorderenergetic_top.not_isHyperenergetic

/-- Concrete witness from Section 6 (Gutman 2001): there exists a hyperenergetic simple graph on
`Fin 12` (the `3`-partite Turán/crown multipartite graph $K_{4,4,4}$ has energy `32 > 22`); note
that `SimpleGraph.isHyperenergetic_boxProd_top_fin_four` in
`PaperLib.Combinatorics.SimpleGraph.Energetic` also provides a smaller witness on `Fin 8`. -/
theorem exists_isHyperenergetic_fin_twelve :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj), G.IsHyperenergetic := by
  let e : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  let G : SimpleGraph (Fin 12) := (SimpleGraph.crownMultipartiteGraph 3 4).map e.toEmbedding
  classical
  let φ : SimpleGraph.crownMultipartiteGraph 3 4 ≃g G :=
    SimpleGraph.Iso.map e (SimpleGraph.crownMultipartiteGraph 3 4)
  refine ⟨G, inferInstance, ?_⟩
  rw [← SimpleGraph.Iso.isHyperenergetic_iff φ, SimpleGraph.isHyperenergetic_iff_of_nonempty,
    SimpleGraph.energy_crownMultipartiteGraph (by decide) (by decide)]
  norm_num [Fintype.card_prod, Fintype.card_fin]
/-- A finite `k`-uniform hypergraph `H` on `V` is *Seidel hyperenergetic*. -/
def IsSeidelHyperenergetic {k : ℕ} (H : UniformHypergraph k V) : Prop :=
  seidelEnergy (UniformHypergraph.complete k V) < seidelEnergy H
theorem isSeidelHyperenergetic_def {k : ℕ} (H : UniformHypergraph k V) :
    IsSeidelHyperenergetic H ↔
      seidelEnergy (UniformHypergraph.complete k V) < seidelEnergy H := by rfl
@[simp, grind =] theorem isSeidelHyperenergetic_iff {k : ℕ} {H : UniformHypergraph k V} :
    IsSeidelHyperenergetic H ↔
      seidelEnergy (UniformHypergraph.complete k V) < seidelEnergy H := by rfl
/-- A finite `k`-uniform hypergraph `H` on `V` is *Seidel non-hyperenergetic*. -/
def IsSeidelNonHyperenergetic {k : ℕ} (H : UniformHypergraph k V) : Prop :=
  seidelEnergy H < seidelEnergy (UniformHypergraph.complete k V)
theorem isSeidelNonHyperenergetic_def {k : ℕ} (H : UniformHypergraph k V) :
    IsSeidelNonHyperenergetic H ↔
      seidelEnergy H < seidelEnergy (UniformHypergraph.complete k V) := by rfl
@[simp, grind =] theorem isSeidelNonHyperenergetic_iff {k : ℕ} {H : UniformHypergraph k V} :
    IsSeidelNonHyperenergetic H ↔
      seidelEnergy H < seidelEnergy (UniformHypergraph.complete k V) := by rfl
/-- Mutual exclusion between `IsSeidelHyperenergetic` and `IsSeidelNonHyperenergetic`. -/
theorem not_isSeidelNonHyperenergetic_of_isSeidelHyperenergetic {k : ℕ} {H : UniformHypergraph k V}
    (h : IsSeidelHyperenergetic H) : ¬ IsSeidelNonHyperenergetic H :=
  fun h' ↦ lt_asymm (isSeidelHyperenergetic_iff.mp h) (isSeidelNonHyperenergetic_iff.mp h')
/-- Converse mutual exclusion between `IsSeidelNonHyperenergetic` and `IsSeidelHyperenergetic`. -/
theorem not_isSeidelHyperenergetic_of_isSeidelNonHyperenergetic {k : ℕ} {H : UniformHypergraph k V}
    (h : IsSeidelNonHyperenergetic H) : ¬ IsSeidelHyperenergetic H :=
  fun h' ↦ lt_asymm (isSeidelNonHyperenergetic_iff.mp h) (isSeidelHyperenergetic_iff.mp h')
/-- `UniformHypergraph.complete k V` is not Seidel hyperenergetic. -/
theorem not_isSeidelHyperenergetic_complete (k : ℕ) :
    ¬ IsSeidelHyperenergetic (UniformHypergraph.complete k V) := by
  rw [isSeidelHyperenergetic_iff]; exact lt_irrefl _
/-- `UniformHypergraph.complete k V` is not Seidel non-hyperenergetic. -/
theorem not_isSeidelNonHyperenergetic_complete (k : ℕ) :
    ¬ IsSeidelNonHyperenergetic (UniformHypergraph.complete k V) := by
  rw [isSeidelNonHyperenergetic_iff]; exact lt_irrefl _
/-- Isomorphism invariance of `IsSeidelHyperenergetic`. -/
theorem isSeidelHyperenergetic_iff_of_iso {k : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    IsSeidelHyperenergetic F ↔ IsSeidelHyperenergetic H := by
  rw [isSeidelHyperenergetic_iff, isSeidelHyperenergetic_iff,
    seidelEnergy_complete_congr φ.toEquiv, seidelEnergy_eq_of_iso φ]
/-- Isomorphism invariance of `IsSeidelNonHyperenergetic`. -/
theorem isSeidelNonHyperenergetic_iff_of_iso {k : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    IsSeidelNonHyperenergetic F ↔ IsSeidelNonHyperenergetic H := by
  rw [isSeidelNonHyperenergetic_iff, isSeidelNonHyperenergetic_iff,
    seidelEnergy_complete_congr φ.toEquiv, seidelEnergy_eq_of_iso φ]
/-- For every `3 ≤ k`, `hypertriangle k _` is Seidel non-hyperenergetic. -/
theorem isSeidelNonHyperenergetic_hypertriangle {k : ℕ} (hk : 3 ≤ k) :
    IsSeidelNonHyperenergetic (hypertriangle k (by omega)) :=
  isSeidelNonHyperenergetic_iff.mpr (seidelEnergy_hypertriangle_lt_complete hk)
/-- Concrete witness: the single-edge `2`-uniform hypergraph on `Fin 4` is Seidel hyperenergetic. -/
theorem exists_isSeidelHyperenergetic_two_fin_four :
    ∃ H : UniformHypergraph 2 (Fin 4), IsSeidelHyperenergetic H := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
        (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩ }
  let _ : DecidableRel G.Adj := fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ _))
  refine ⟨G.toUniformHypergraph, ?_⟩
  rw [isSeidelHyperenergetic_iff, seidelEnergy_complete (by norm_num) (by decide)]
  let p : Fin 2 → ℕ := fun _ ↦ 2; let c : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 1
  let b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let e : (Σ i : Fin 2, Fin (p i)) ≃ Fin 4 :=
    { toFun := fun u ↦ ⟨2 * u.1.val + u.2.val, by
        rcases u with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> decide⟩
      invFun := fun v ↦ ⟨⟨v.val / 2, by omega⟩, ⟨v.val % 2, by dsimp [p]; omega⟩⟩
      left_inv := fun ⟨i, j⟩ ↦ by
        fin_cases i <;> fin_cases j <;>
          exact Sigma.ext (Fin.ext (by decide)) (heq_of_eq (Fin.ext (by decide)))
      right_inv := fun v ↦ by fin_cases v <;> rfl }
  have hre : Matrix.reindex e e (Matrix.blockEquitableMatrix p c b) =
      seidelMatrix G.toUniformHypergraph ℝ := by
    rw [seidelMatrix_toUniformHypergraph G ℝ]; ext u v; by_cases huv : u = v
    · subst huv; simp
    · have huv' : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockEquitableMatrix_apply,
        SimpleGraph.seidelMatrix_apply]; simp only [huv, huv', ↓reduceIte]
      fin_cases u <;> fin_cases v <;> simp [G, e, p, c, b] at huv ⊢
  let Q := Matrix.blockEquitableQuotient p c b
  have hdet : Q.det < 0 := by
    rw [Matrix.det_fin_two]; dsimp [Q, p, c, b, Matrix.blockEquitableQuotient_apply]; norm_num
  have hrad : Q.trace ^ 2 - 4 * Q.det = (2 : ℝ) ^ 2 * 5 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp [Q, p, c, b, Matrix.blockEquitableQuotient_apply]; norm_num
  have hQ_energy : Q.charpolyEnergy = 2 * Real.sqrt 5 := by
    rw [Matrix.charpolyEnergy_two_by_two_of_det_lt_zero hdet, hrad, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hH_energy : seidelEnergy G.toUniformHypergraph = 2 * Real.sqrt 5 + 2 := by
    rw [seidelEnergy_eq_of_reindex_blockEquitableMatrix (fun _ ↦ by decide) c b e hre]
    change Q.charpolyEnergy + ∑ i : Fin 2, ((p i - 1 : ℕ) : ℝ) * |c i| = 2 * Real.sqrt 5 + 2
    rw [hQ_energy, Fin.sum_univ_two]; dsimp [p, c]; norm_num
  have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hH_energy]; norm_num [Fintype.card_fin]; linarith

end Hyperenergetic

end Papers.arxiv_2606_17817
