module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Equitable Partitions and Quotient Spectra for `arXiv:2609.21529`

Formalization of graph-theoretic equitable partitions and quotient spectral properties for
*Spectral Extremal Graphs without a $K_k$-Factor* (`arXiv:2609.21529`):

- **Equitable partitions and quotient spectra**: `IsEquitablePartition G π B`, equivalence with
  `Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)`, quotient characteristic polynomial
  divisibility `B.charpoly ∣ (G.adjMatrix ℝ).charpoly`, and spectral-radius equality
  `B.realSpectralRadius = G.adjSpectralRadius` for nonempty (in particular connected) graphs.

## Main declarations

- `Papers.arxiv_2609_21529.IsEquitablePartition`
- `Papers.arxiv_2609_21529.isEquitablePartition_iff_matrix`
- `Papers.arxiv_2609_21529.IsEquitablePartition.charpoly_dvd`
- `Papers.arxiv_2609_21529.IsEquitablePartition.realSpectralRadius_eq_adjSpectralRadius`
- `Papers.arxiv_2609_21529.IsEquitablePartition.connected_realSpectralRadius_eq_adjSpectralRadius`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`):
- Section 2.2 (`main-15.tex:320-326`): `Definition \ref{def:cve}`, `Lemma \ref{lem:cve}`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2609_21529

section EquitablePartition

/-- A vertex partition `π : V → κ` of a finite simple graph `G` is **equitable** with quotient
matrix `B : Matrix κ κ ℝ` if for every vertex `i : V` and cell `b : κ`, the number of neighbors
of `i` in cell `b` equals `B (π i) b`. -/
@[expose] def IsEquitablePartition {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) : Prop :=
  ∀ (i : V) (b : κ), (((G.neighborFinset i).filter (fun j ↦ π j = b)).card : ℝ) = B (π i) b

/-- Definitional unfolding of `IsEquitablePartition`. -/
theorem isEquitablePartition_def {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) :
    IsEquitablePartition G π B =
      ∀ (i : V) (b : κ),
        (((G.neighborFinset i).filter (fun j ↦ π j = b)).card : ℝ) = B (π i) b :=
  rfl

/-- Characterization of `IsEquitablePartition`. -/
@[simp, grind =]
theorem isEquitablePartition_iff {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) :
    IsEquitablePartition G π B ↔
      ∀ (i : V) (b : κ),
        (((G.neighborFinset i).filter (fun j ↦ π j = b)).card : ℝ) = B (π i) b :=
  Iff.rfl

private lemma sum_filter_adjMatrix_eq_card_filter_neighborFinset {V κ : Type*} [Fintype V]
    [DecidableEq κ] (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (i : V) (b : κ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), G.adjMatrix ℝ i j =
      (((G.neighborFinset i).filter (fun j ↦ π j = b)).card : ℝ) := by
  classical
  have h1 :
      ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), G.adjMatrix ℝ i j =
        ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), if G.Adj i j then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [adjMatrix_apply]
  have hset :
      (Finset.univ.filter (fun j ↦ π j = b)).filter (fun j ↦ G.Adj i j) =
        (G.neighborFinset i).filter (fun j ↦ π j = b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset, and_comm]
  rw [h1, ← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- A graph-theoretic equitable partition `(π, B)` of `G` is equivalent to the matrix equitable
partition `Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)`. -/
theorem isEquitablePartition_iff_matrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → κ) (B : Matrix κ κ ℝ) :
    IsEquitablePartition G π B ↔ Matrix.IsEquitablePartition π B (G.adjMatrix ℝ) := by
  rw [isEquitablePartition_iff, Matrix.isEquitablePartition_iff]
  exact forall₂_congr fun i b ↦ by
    rw [sum_filter_adjMatrix_eq_card_filter_neighborFinset]

/-- Bridge from `IsEquitablePartition G π B` to
`Matrix.IsEquitablePartition π B (G.adjMatrix ℝ)`. -/
theorem IsEquitablePartition.toMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) :
    Matrix.IsEquitablePartition π B (G.adjMatrix ℝ) :=
  (isEquitablePartition_iff_matrix G π B).mp h

/-- Under a surjective equitable partition `(π, B)` of `G`, every entry of `B` is nonnegative. -/
theorem IsEquitablePartition.quotient_nonneg {V κ : Type*} [Fintype V] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} (hπ : Function.Surjective π)
    {B : Matrix κ κ ℝ} (h : IsEquitablePartition G π B) (a b : κ) :
    0 ≤ B a b := by
  obtain ⟨i, rfl⟩ := hπ a
  rw [← (isEquitablePartition_iff G π B).mp h i b]
  exact Nat.cast_nonneg _

/-- Quotient characteristic polynomial divisibility: if `(π, B)` is a surjective equitable
partition of `G`, then `B.charpoly ∣ (G.adjMatrix ℝ).charpoly`. -/
theorem IsEquitablePartition.charpoly_dvd {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) :
    B.charpoly ∣ (G.adjMatrix ℝ).charpoly :=
  h.toMatrix.charpoly_dvd hπ

/-- Quotient spectral-radius equality: on a nonempty finite vertex type `V`, if `(π, B)` is a
surjective equitable partition of `G`, then `B.realSpectralRadius = G.adjSpectralRadius`. -/
theorem IsEquitablePartition.realSpectralRadius_eq_adjSpectralRadius {V κ : Type*}
    [Fintype V] [Nonempty V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → κ} (hπ : Function.Surjective π)
    {B : Matrix κ κ ℝ} (h : IsEquitablePartition G π B) :
    B.realSpectralRadius = G.adjSpectralRadius := by
  have hκ : Nonempty κ := Nonempty.map π ‹Nonempty V›
  have hA_symm : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hA_herm : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA_symm
  have hA_nn : ∀ i j, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  have hgreat :
      IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.adjSpectralRadius := by
    have hg := h.toMatrix.isGreatest_isRoot_charpoly_maxEigenvalue hπ hA_herm hA_nn
    rwa [← G.adjSpectralRadius_eq_maxEigenvalue] at hg
  have hle_B : G.adjSpectralRadius ≤ B.realSpectralRadius := by
    have hmem : G.adjSpectralRadius ∈ spectrum ℝ B :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hgreat.1
    obtain ⟨w, hw_ne, hBw⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
    exact (le_abs_self G.adjSpectralRadius).trans
      (Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hBw)
  have hB_le : B.realSpectralRadius ≤ G.adjSpectralRadius := by
    obtain ⟨r, hr0, hρ, v, -, hv_ne, hBv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (h.quotient_nonneg hπ)
    have hr_eq : B.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (B.map (↑) : Matrix κ κ ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    have hr_root : B.charpoly.IsRoot r :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mp
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩)
    rw [hr_eq]
    exact hgreat.2 hr_root
  exact le_antisymm hB_le hle_B

/-- Connected quotient spectral-radius equality: if `G` is connected and `(π, B)` is a
surjective equitable partition of `G`, then `B.realSpectralRadius = G.adjSpectralRadius`. -/
theorem IsEquitablePartition.connected_realSpectralRadius_eq_adjSpectralRadius
    {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {π : V → κ} (hπ : Function.Surjective π) {B : Matrix κ κ ℝ}
    (h : IsEquitablePartition G π B) :
    B.realSpectralRadius = G.adjSpectralRadius :=
  have : Nonempty V := hG.nonempty
  h.realSpectralRadius_eq_adjSpectralRadius hπ

end EquitablePartition

end Papers.arxiv_2609_21529
